import { captureScene, WIDTH, HEIGHT, probePixel } from "./model.js";
import { control, number } from "../common/lesson-view.js";
import { scenePanels } from "./figures.js";
import { windowSamples } from "./scene.js";
import { grayCode } from "./raster.js";
let key, cached;
const windowShowcase = {
  exposure: 0,
  eiStops: 0,
  metered: 0,
  record: 0,
  bits: 10,
  monitor: -1.5,
};
export const spec = {
  title: "捕获、记录与监看中的白点",
  alt: "互动示意：同一合成场景的捕获、记录、监看与未裁切真值对照",
  intro:
    "切换硬白点与连续肩部，比较枝叶和天空在屏幕上的灰阶。它们的 RAW 和 Log 录自同一次曝光。",
  staticCaption:
    "32000 e⁻满阱，14 bit RAW，10 bit教学Log；EI 800基准、曝光不变、硬白点监看。",
  note: "288×192 单色合成场景。各处 EV 相对于 1000 e⁻，模型省略噪声与暗电流。满阱裁切和 14 bit RAW 量化在前，记录增益和教学 Log 编码在后。监看图先应用高光曲线，再用 Gamma 2.2 生成 8 bit 灰阶。图 5 和图 6 的探针读数采用显示量化前的线性值。",
  controls: [
    control("exposure", "实际曝光补偿", -2, 2, 0.5, 0, "档", 1),
    control("eiStops", "EI相对800", -2, 3, 1, 0, "档"),
    {
      ...control("metered", "曝光规则", 0, 1, 1, 0),
      options: [
        { value: 0, label: "固定实际曝光" },
        { value: 1, label: "按EI少曝" },
      ],
      enabled: (s) => s.eiStops !== 0,
      format: (v) => (v ? "按EI少曝" : "固定实际曝光"),
      hint: (s) =>
        s.eiStops === 0
          ? "当前EI 800，两种规则曝光相同；改变EI后再比较。"
          : "按EI少曝会改变捕获电子数；固定实际曝光则保持收光不变。",
    },
    {
      ...control("record", "EI增益的位置", 0, 1, 1, 0),
      options: [
        { value: 0, label: "记录之后监看" },
        { value: 1, label: "记录Log之前" },
      ],
      enabled: (s) => s.eiStops !== 0,
      format: (v) => (v ? "记录Log之前" : "记录之后监看"),
      hint: (s) =>
        s.eiStops === 0
          ? "当前EI增益为1×，前后位置结果相同；可选“亮窗在记录时合并”比较。"
          : "对照文件Log码与降低监看后的亮区，检查细节是在记录时丢失，还是只在显示时变白。",
    },
    {
      ...control("bits", "教学Log位深", 8, 12, 1, 10, " bit"),
      numeric: { step: 1, unit: "bit" },
    },
    control("monitor", "额外监看补偿", -4, 2, 0.5, windowShowcase.monitor, "档", 1),
    {
      ...control("mapping", "显示高光处理", 0, 1, 1, 0),
      options: [
        { value: 0, label: "硬白点" },
        { value: 1, label: "连续肩部" },
      ],
      format: (v) => (v ? "连续肩部" : "硬白点"),
    },
    {
      ...control("probeX", "探针横向位置", 0, 47, 1, 34),
      numeric: {
        toInput: (v) => ((v + 0.5) / 48) * 100,
        fromInput: (v) => Math.round((v / 100) * 48 - 0.5),
        step: 100 / 48,
        unit: "%宽度",
      },
      hint: "只取48列像素中心，相邻位置相差约2.0833个百分点。",
      format: (v) => `${number(((v + 0.5) / 48) * 100, 0)}%`,
    },
    {
      ...control("probeY", "探针纵向位置", 0, 31, 1, 12),
      numeric: {
        toInput: (v) => ((v + 0.5) / 32) * 100,
        fromInput: (v) => Math.round((v / 100) * 32 - 0.5),
        step: 100 / 32,
        unit: "%高度",
      },
      hint: "只取32行像素中心，相邻位置相差3.125个百分点。",
      format: (v) => `${number(((v + 0.5) / 32) * 100, 0)}%`,
    },
  ],
  presets: [
    {
      label: "亮窗只在监看变白",
      values: { ...windowShowcase, mapping: 0 },
    },
    {
      label: "亮窗在记录时合并",
      values: {
        exposure: 0,
        eiStops: 3,
        metered: 0,
        record: 1,
        bits: 10,
        monitor: -3,
        mapping: 0,
      },
    },
    {
      label: "实际曝光已过量",
      values: {
        exposure: 2,
        eiStops: 0,
        metered: 0,
        record: 0,
        bits: 10,
        monitor: -2,
        mapping: 0,
      },
    },
    {
      label: "用肩部保留层次",
      values: { ...windowShowcase, mapping: 1 },
    },
  ],
  evaluate(s) {
    const next = JSON.stringify([
      s.exposure,
      s.eiStops,
      s.bits,
      s.metered,
      s.record,
      s.mapping,
      s.monitor,
    ]);
    if (key !== next) {
      cached = captureScene(s);
      key = next;
    }
    const m = cached,
      [px, py] = probePixel(s.probeX, s.probeY),
      r = m.records[py * WIDTH + px];
    return {
      ...scenePanels(m, s),
      stats: [
        [
          "图 4 的监看灰阶",
          windowSamples.map(([x, y]) => grayCode(m.monitor[y * WIDTH + x])).join(" / "),
          "枝叶 / 天空，8 bit",
        ],
        [
          "探针场景 / 实际电子均值",
          `${number(r.ev, 2)} EV\n${number(r.mu, 1)} e⁻`,
          `实际曝光比例 ${number(m.exposureRatio, 3)}`,
        ],
        [
          "RAW / 文件Log",
          `${r.rawCode} / ${r.logCode}`,
          "两种码各有自己的满码",
        ],
        [
          "降低监看：文件 / 真值",
          `${number(r.lowerLinear, 5)} / ${number(r.truthLowerLinear, 5)}`,
          "相同线性显示尺度",
        ],
      ],
      reading: `全图${WIDTH * HEIGHT}个样本：传感器达到满阱${m.counts.sensorClipped}，记录输入达到白点${m.counts.recordClipped}，文件舍入到最高码${m.counts.fileWhite}，当前硬监看阈值以上${m.counts.monitorClipped}。肩部模式也保留这个硬白点阈值计数。物理满阱阈值为场景${number(m.sensorThresholdEV, 2)} EV；捕获与记录均未裁切的连续上限为${number(m.fileThresholdEV, 2)} EV，最高有限码的区间另受舍入影响。图5与图6的差异来自裁切和有限编码；真值参考直接来自已知输入。`,
    };
  },
};
