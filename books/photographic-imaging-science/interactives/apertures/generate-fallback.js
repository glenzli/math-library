import { writeFile } from "node:fs/promises";
import { apertureBudget } from "./model.js";
import { rayFigure, maskFigure } from "./figures.js";
const m = apertureBudget(),
  options = { showProbes: true },
  embed = (svg, x, y, w, h) =>
    svg.replace("<svg ", `<svg x="${x}" y="${y}" width="${w}" height="${h}" `);
await writeFile(
  new URL("./fallback.svg", import.meta.url),
  `<svg xmlns="http://www.w3.org/2000/svg" width="800" height="940" viewBox="0 0 800 940" role="img" aria-label="互动示意：三条光线的首次遮挡位置与入口平面的三圆交集" style="color:#263c33;font:14px sans-serif"><style>text{fill:currentColor;font-family:sans-serif}</style><rect width="800" height="940" fill="#fafbf9"/><text x="30" y="42" font-size="24">离轴光束怎样被三个圆孔截光</text><text x="30" y="77">视场 2°，前、中、后通光半径为 4、1.5、1.2 mm。两薄组为 10、20 D。</text>${embed(rayFigure(m, 100, options), 30, 100, 740, 398)}${embed(maskFigure(m, options), 30, 535, 420, 350)}${m.probes.map((ray, i) => `<text x="470" y="${575 + i * 30}"><tspan fill="${ray.color}" font-weight="bold">${ray.label}</tspan>　${ray.passed ? "到达" : "止于"}${ray.end}${ray.passed ? "" : `（${ray.height.toFixed(3)} &gt; ${ray.radius.toFixed(3)} mm）`}</text>`).join("")}<text x="470" y="705">光线格面积 ${m.sample.area.toFixed(5)} mm²</text><text x="470" y="750">解析交集面积 ${m.truth.toFixed(5)} mm²</text><text x="470" y="795">相对轴上 ${(100 * m.relativeArea).toFixed(3)}%</text><text x="470" y="840">蓝色填充为共同通光区域。</text><text x="30" y="918">侧面投影省略 hᵧ。入口图的圆是通光条件投影，A、B、C 为实际入口位置。</text></svg>`,
);
