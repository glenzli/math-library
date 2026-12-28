# The zero mapping cone split triangle and its actual rotation

- Exact source: [books/homological-algebra/10_triangles_truncations_and_cohomology.md:103–107](../../../books/homological-algebra/10_triangles_truncations_and_cohomology.md#L103-L107), SHA256 `720ded946bbe8cdae42bf6ceae60f2e9754314591411a5ed073d1668d1896744`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:271–280](../../../books/homological-algebra/SOLUTIONS.md#L271-L280), SHA256 `fbe2d17860b8c68d26284a3798830d8969b7f1479387e8c9cc1ee79fb75321b5`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and Chapter 10 exact definition 5–11 and rotation formula 20–21 byte-identical in current source.
- Context SHA256: definition `c441b89995ee8bbf429710eaa1d5e68bca1c72e2b09e45206eee4835c2acc32b`, rotation formula `d3fe14f731bd10eff30d13597cfca55412072b45d0ec621b11c39f4c3d4be75e`.

## Mathematical scope

精确原题103–107、题解271–280和第十章锥三角定义5–11/旋转公式20–21在固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致；其他非必要上下文有文字差异，未在范围内，未触碰。在任意阿贝尔范畴中取真正零链映射 X→Y；cone 是 Mathlib 的真实 mappingCone，tri 是真正的标准锥三角。inclY 使用真实原锥右包含；projY 与 inclX 使用 Mathlib 真实 mappingCone.desc/lift（零交叉项保证为链映射）；projX 是实际第三箭头的负值。projY_component/inclX_component 核验真实双积分量；inclY_projY、inclY_projX、inclX_projY、inclX_projX 核验四种包含投影复合严格为恒等或零；split_identity 以真实映射锥双积泛性质核验两个投影包含之和是真正复形恒等。splitIso 通过这组真链映射构造实际复形链同构 cone≅Y⊞X[1]，故微分真实分块且无跨项；second_arrow/third_arrow 分别核验实际锥三角第二箭头在此严格同构下为 Y 的包含，第三箭头严格是 X[1] 的负投影。splitTriangleIso 为实际三角严格同构；rotatedIso 通过真正 rotate 函子给出旋转三角同构，rotated_first/second/third 核验真实旋转三个箭头为包含、负投影、零，正合题解。derived_split_distinguished 与 derived_rotated_distinguished 用真正 Q.mapTriangle 及旋转比较确认导出范畴中二者皆属特异三角。完整精确题答，不声称处理上下文其他命题或重证一般三角范畴。仅固定 Mathlib 依赖。

## Verification

All 26 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
