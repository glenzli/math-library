import { writeFile } from "node:fs/promises";
import { exposureMarks } from "./figures.js";
import { equalExposureTime, exposureBudget } from "./model.js";

const baseline = exposureBudget();
const fNumber = Math.sqrt(32);
const matched = exposureBudget({
  ...baseline.p,
  fNumber,
  exposureMs: equalExposureTime(baseline.p, fNumber),
});
const photonScale = Math.max(baseline.photons, matched.photons);
const motionScale = 330 / Math.max(baseline.motionPixels, matched.motionPixels);
const title = "等曝光下的光子数与运动轨迹";

const panels = [
  { label: "固定基准", model: baseline },
  { label: "等曝光，收小一档", model: matched },
].map(({ label, model }, i) => {
  const x = 28 + 432 * i;
  return `<g transform="translate(${x} 0)">
    <rect x="0" y="65" width="412" height="247" rx="8" fill="#fff" stroke="#dde4e9"/>
    <text x="15" y="94" font-size="20" font-weight="600">${label}</text>
    <text x="397" y="94" font-size="17" text-anchor="end">f/${model.p.fNumber.toFixed(2)} · ${model.p.exposureMs.toFixed(3)} ms</text>
    <g class="plot" transform="translate(5 115) scale(.93)">
      ${exposureMarks(model, 100, photonScale, motionScale)}
    </g>
    <text x="15" y="288" font-size="18">结束时约 ${model.photons.toFixed(0)} 个平均光子</text>
  </g>`;
}).join("");

await writeFile(
  new URL("./fallback.svg", import.meta.url),
  `<svg xmlns="http://www.w3.org/2000/svg" width="900" height="335" viewBox="0 0 900 335" role="img" aria-label="互动示意：${title}">
    <style>text{fill:#25303b;font-family:Arial,"PingFang SC",sans-serif}.plot text{font-size:15px}</style>
    <rect width="900" height="335" fill="#fafbfc"/>
    <text x="28" y="39" font-size="25" font-weight="600">${title}</text>
    ${panels}
  </svg>\n`,
);
