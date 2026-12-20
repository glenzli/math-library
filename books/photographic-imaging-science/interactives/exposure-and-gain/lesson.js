import { control, number } from "../common/lesson-view.js";
import { signalChain } from "../signal-chain/model.js";

const regions = [
  { label: "暗部像素", exposure: -4 },
  { label: "亮部像素", exposure: -3.5 },
];
const factor = 4;
const integer = new Intl.NumberFormat("zh-CN", { maximumFractionDigits: 0 });

export const spec = {
  title: "延长曝光和提高模拟增益",
  alt: "互动示意：延长曝光和提高模拟增益的电荷与记录码对照",
  intro: "三种拍法使用同一光圈和显影。电子数按一个像素计算，DN 是写入文件的码值。",
  staticCaption: "暗部像素 · 4 μm 像素，550 nm，基准像面曝光量 10⁻⁴ J/m²。",
  note: "先算平均光生电子数，再代入 32,000 e⁻ 满阱、14 bit 模数转换和 Gamma 2.2 显示编码。显示码取 0 至 1。",
  controls: [
    {
      ...control("region", "取景区域", 0, regions.length - 1, 1, 0),
      discrete: true,
      options: regions.map(({ label }, value) => ({ value, label })),
    },
  ],
  evaluate({ region }) {
    const { exposure } = regions[Math.floor(region)];
    const shots = [
      { label: "基准拍摄", exposure, gain: 1 },
      { label: "模拟增益调到 4 倍", exposure, gain: factor },
      {
        label: "快门时间延长到 4 倍",
        exposure: exposure + Math.log10(factor),
        gain: 1,
      },
    ];
    return {
      stats: shots.map(({ label, exposure, gain }) => {
        const { electrons, captured, volts, code, display } = signalChain({
          exposure,
          gain,
        });
        let detail = "显示码 " + number(display, 3);
        if (captured < electrons) {
          detail = "像素先装满";
        } else if (volts * gain >= 1) {
          detail = "读出先到上限";
        }
        return [
          label,
          integer.format(captured) + " e⁻",
          integer.format(code) + " DN · " + detail,
        ];
      }),
      reading: "后两组的记录码相同。切换取景区域，比较两组的像素电荷和先达到的上限。",
    };
  },
};
