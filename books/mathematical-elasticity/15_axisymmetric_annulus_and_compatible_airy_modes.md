# 第十五章　轴对称圆环：双调和模态与单值位移

在均匀圆环里，轴对称条件让偏微分问题变成只沿半径变化的方程。看似只要写出双调和的 Airy 势、再把内外两条边的牵引配好，就解决了所有条件。实际上圆环还有一项局部满足方程、绕孔以后位移却不能接回去的模态。本章把四种径向势逐个分清，证明哪一种必须去掉，再算出在给定两边径向应力时真正由单值位移产生的场。

## 15.1 径向双调和解的四个成分

取圆环 $a<r<b$，$r=|x|$，使用径向、切向的正交单位向量 $e_r,e_\vartheta$。本章限定应力在这一组基下是仅依赖 $r$ 的对角矩阵，分量记为 $\Sigma_{rr},\Sigma_{\vartheta\vartheta}$。写成 $\Sigma=\Sigma_{\vartheta\vartheta}I+(\Sigma_{rr}-\Sigma_{\vartheta\vartheta})e_r e_r^{\mathsf T}$，用 $\operatorname{div}e_r=1/r$ 和 $(e_r\cdot\nabla)e_r=0$，可知无体力平衡为
$$
\Sigma_{rr}'+(\Sigma_{rr}-\Sigma_{\vartheta\vartheta})/r=0 .
$$
它等价于存在径向 Airy 势 $\Phi(r)$，满足 $\Phi'=r\Sigma_{rr}$ 和 $\Phi''=\Sigma_{\vartheta\vartheta}$。后一关系由第一式求导及平衡得到；也与径向 Hessian 经第七章的 $J$ 转换吻合。

取均匀二维各向同性本构 $\Sigma=2\mu E+\lambda\operatorname{tr}(E)I$，其中 $\mu>0,\lambda+\mu>0$。由[第七章](07_planar_compatibility_and_airy_potentials.md)的相容计算，局部相容要求且只要求 $\Delta^2\Phi=0$。

**命题 15.1（所有径向双调和势）。** 这时 $\Phi(r)$ 是
$$
c_0+c_{\log}\log r+c_2 r^2+c_{2\log}r^2\log r
$$
的形式，其中四个系数互相独立。

**证明。** 径向 Laplace 算子为 $\Delta_r\Phi=r^{-1}(r\Phi')'$。令 $y=\Delta_r\Phi$，则 $(ry')'=0$ 给 $y=A+B\log r$。再解 $(r\Phi')'=ry$，两次积分给两个齐次项 $1,\log r$ 与两个特解项 $r^2,r^2\log r$。反向直接代入：前两项 Laplace 为零，后两项分别给 $4$ 和 $4+4\log r$，再取一次 Laplace 皆为零。它们的线性独立也由这两次求解或逐项施算子得到。经典平面应力展开的背景可参见 [Michell 的论文](https://doi.org/10.1112/plms/s1-31.1.100)。

## 15.2 需要匹配的是单值位移

**定理 15.2（径向应力的全局相容性）。** 命题 15.1 的势在上述材料中产生全局单值位移，当且仅当 $c_{2\log}=0$。若 $c_{2\log}\ne0$，局部位移仍存在，但可选一支局部位移使逆时针一圈的增量为
$$
2\pi\,c_{2\log}\frac{\lambda+2\mu}{\mu(\lambda+\mu)}\,Jx .
$$

**证明。** 径向位移 $u=v(r)e_r$ 的应变是 $E_{rr}=v'$、$E_{\vartheta\vartheta}=v/r$，剪切分量为零。因此径向解存在恰要求
$$
E_{rr}=E_{\vartheta\vartheta}+r E_{\vartheta\vartheta}' .
$$
即便开始允许任意单值位移，该式仍然必要：应变对旋转和反射协变，若有一个全局位移，将 $R^{-1}u(Rx)$ 对所有圆周旋转 $R$ 取平均，不改变其应变，只使位移旋转协变。再和它经一条坐标轴反射所得的位移平均，得到同时反射协变的位移，在径向线上不存在切向分量，故必为径向。反过来满足上式时取 $v=r E_{\vartheta\vartheta}$ 即可构造单值位移。

对 $\log r$，应力为 $(r^{-2},-r^{-2})$，有径向位移 $v=-1/(2\mu r)$；对 $r^2$，应力为 $(2,2)$，有径向位移 $v=r/(\lambda+\mu)$。常数势应力为零。对 $r^2\log r$，应力为 $(2\log r+1,\,2\log r+3)$。利用
$$
E=\frac1{2\mu}\left(\Sigma-\frac{\lambda}{2(\lambda+\mu)}\operatorname{tr}(\Sigma) I\right)
$$
得到 $E_{\vartheta\vartheta}-E_{rr}=1/\mu$ 且 $r E_{\vartheta\vartheta}'=1/(\lambda+\mu)$。因此该项使 $E_{\vartheta\vartheta}+r E_{\vartheta\vartheta}'-E_{rr}$ 等于非零常数，按系数线性叠加后，记这个总常数为 $k=c_{2\log}(\lambda+2\mu)/[\mu(\lambda+\mu)]$。当它非零时，单值位移不存在。在一支局部角度 $\vartheta$ 下可取
$$
u(r,\vartheta)=r(E_{\vartheta\vartheta}(r)-k)e_r+k r\vartheta e_\vartheta .
$$
其径向应变为 $E_{\vartheta\vartheta}+rE_{\vartheta\vartheta}'-k=E_{rr}$；切向应变为 $E_{\vartheta\vartheta}-k+k=E_{\vartheta\vartheta}$；剪切项中 $\partial_r(k r\vartheta)$ 与 $k r\vartheta/r$ 相消，径向位移与角度无关，故剪切为零。角度增加 $2\pi$ 时，$u$ 增加 $2\pi k Jx$，即所述结果。

这样，同一个势可在圆环上全局单值，甚至给出两边总力和总矩均为零，却仍因应变绕路增量而不可用单值位移实现。第十四章的 Airy 判据与本章的位移判据处理的是两个不同层次。

## 15.3 两边径向应力的可实现解

**推论 15.3（圆环的径向响应）。** 给定 $\Sigma_{rr}(a)=T_a,\ \Sigma_{rr}(b)=T_b$，允许单值位移的轴对称应力唯一，其径向位移可写为 $v(r)=A r+B/r$，其中
$$
A=\frac{T_b b^2-T_a a^2}{2(\lambda+\mu)(b^2-a^2)},\qquad
B=\frac{(T_b-T_a)a^2b^2}{2\mu(b^2-a^2)} .
$$
这里 $T_a,T_b$ 是径向应力分量，不是两个边界上同向的牵引矢量；压强 $p_a,p_b$ 对应 $T_a=-p_a,T_b=-p_b$，内部边界实际外法向是 $-e_r$。

**证明。** 定理 15.2 保留的两个非常数项分别给与 $r$ 和 $1/r$ 成比例的位移。代入本构得到 $\Sigma_{rr}=2(\lambda+\mu)A-2\mu B/r^2$ 与 $\Sigma_{\vartheta\vartheta}=2(\lambda+\mu)A+2\mu B/r^2$。在不同的两个半径代入已知值，解这两个线性方程即得。系数行列式非零使这一轴对称相容应力唯一。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 写出 $1,\log r,r^2,r^2\log r$ 四个势的 $(\Sigma_{rr},\Sigma_{\vartheta\vartheta})$。同时指出哪一项单独没有非零应力、哪一项不能来自单值位移。

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 若两侧给相同径向应力 $T_a=T_b=T$，求位移和应力，说明为什么此时没有 $1/r$ 的位移项。

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 当 $a=1,b=2,\lambda=\mu=1$，且内压为 $1$、外压为 $0$ 时，求 $v,\Sigma_{rr},\Sigma_{\vartheta\vartheta}$，再核对两边牵引的方向。

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 对 $\Phi=r^2\log r$、$\lambda=\mu=1$，计算绕孔一圈的无穷小刚体增量。能否在所有位置加同一个无穷小刚体位移，把这项增量消掉？

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 在 $1<r<2$ 上给 $r^2\log r$ 加一个 $c r^2+d\log r$，使内外两边均无牵引。解释所得非零应力为何没有违背零牵引问题的唯一性。

</div>
