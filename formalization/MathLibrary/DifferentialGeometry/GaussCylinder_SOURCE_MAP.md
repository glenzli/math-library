# Exercise 40.2 — actual arc-length Euclidean cylinder implementation of Gauss-Codazzi

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter40 lines127–131, answer2125–2129, context5–20,22–47,49–74. Actual linear arc-length reparametrization, true immersion and normal, fixed shape, Gauss-Codazzi and periodicity.

完整原题和配答：直接复用已验收的真实圆柱角坐标参数、外法向延拓与真实主方向，通过实际连续线性换参(v,u/R)和真实Fréchet链式法则得到源全域弧长参数的原公式和全部切向导数；实际欧氏内积正交单位基给拉回度量相等及微分注入。实际外向单位法向及所有切向正交、真实Fréchet法向导数与S的全向量关系证明给定对角主值。真固定连续线性S、自伴第二基本形式；复用精确Mathlib C²/实际Lie括号的微分交换证明真实平面曲率零，实际rank-one Gauss右项消失；对任意可微切向场真实∇S=0推出Codazzi。不假定待证兼容结论。真实参数移2πR后地图相同、参数不相同，证明不是全局单射而仍全域光滑等距浸入。只计此真实特例，不冒称一般多图基本定理。

Exact source SHA256: 937803b19555ee480f60fde5932939aaed8db0bf8394cf6a9c8cbe5ebb1da4f7

Exact paired answer SHA256: 9e49dc2d2d89ffb10f13880a598bbd25216cfa31640ebfe552e33d8073e0bbdb
