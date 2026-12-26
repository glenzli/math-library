# 习题解答

## 第一章

<div data-mb-solution="rhs01-flat-torus-answer" data-mb-for="rhs01-flat-torus">

**解答 1.1。** 二维环面的单位元切空间可用 $\mathbb R^2$ 表示。给定矩阵对向量 $(a,b)$ 的平方型为 $2a^2+2ab+2b^2=a^2+b^2+(a+b)^2$，所以正定。环面群交换，$\operatorname{Ad}$ 作用恒等，故命题 1.1 使所构造度量双不变。Lie 括号恒为零，代入定理 1.2 的截面曲率公式，得到每处曲率均为零。

</div>

<div data-mb-solution="rhs01-not-bi-invariant-answer" data-mb-for="rhs01-not-bi-invariant">

**解答 1.2。** 取绕 $e_3$ 正向旋转 $\pi/2$ 的矩阵 $g$，则 $g e_1=e_2$。正文给出 $\operatorname{Ad}_g A_{e_1}=A_{e_2}$。前一个向量的平方范数为 $1$，像的平方范数为 $2$，所以这个伴随作用不保内积。由命题 1.1，左不变度量无法同时保持全部右平移。

</div>

<div data-mb-solution="rhs01-trace-inner-product-answer" data-mb-for="rhs01-trace-inner-product">

**解答 1.3。** 向量三重积给 $A_uA_vw=v(u\cdot w)-w(u\cdot v)$，所以矩阵为 $v u^{\mathsf T}-(u\cdot v)I_3$。秩一矩阵 $v u^{\mathsf T}$ 的迹为 $u\cdot v$，因此 $\operatorname{tr}(A_uA_v)=-2u\cdot v$。将二者共轭后相乘得到 $gA_uA_v g^{-1}$，其迹与 $A_uA_v$ 相同。因此 $-\frac12\operatorname{tr}(A_uA_v)$ 在共轭下保持。

</div>

<div data-mb-solution="rhs01-product-curvature-answer" data-mb-for="rhs01-product-curvature">

**解答 1.4。** 乘积群的伴随作用逐因子给出。$SO(3)$ 的内积保持共轭，圆的伴随作用恒等，因此直和内积保持共轭。由命题 1.1 得双不变性。取 $SO(3)$ 因子中的正交单位方向 $(A_{e_1},0)$、$(A_{e_2},0)$，其括号为 $(A_{e_3},0)$，范数为一，所以该平面曲率为 $1/4$。任一纯 $SO(3)$ 截面也由正文同样计算。若取 $(A_{e_1},0)$ 和 $(0,U)$，其中 $U$ 是非零圆方向，两方向属于不同因子，括号为零，故混合平面的曲率为零。

</div>

<div data-mb-solution="rhs01-rotation-geodesic-answer" data-mb-for="rhs01-rotation-geodesic">

**解答 1.5。** $A_{e_3}$ 在 $e_1,e_2$ 平面上把 $e_1$ 送到 $e_2$、把 $e_2$ 送到 $-e_1$，并消去 $e_3$。因此其指数是

$$
 \exp(t A_{e_3})=
 \begin{pmatrix}\cos t&-\sin t&0\\
                 \sin t& \cos t&0\\
                 0&0&1\end{pmatrix}.
$$

对该矩阵求导也可直接核对它满足 $g'=gA_{e_3}$、$g(0)=I$。按推论 1.3 这是测地线。其速度是 $A_{e_3}$ 的左平移，而左平移保持范数，所以速度恒为 $|e_3|=1$。

</div>

## 第二章

<div data-mb-solution="rhs02-sphere-tangent-block-answer" data-mb-for="rhs02-sphere-tangent-block">

**解答 2.1。** 定义

$$
 A_u=\begin{pmatrix}0&-u^{\mathsf T}\\u&0_{n\times n}\end{pmatrix}
 \in\mathfrak{so}(n+1).
$$

球面投影是 $g\mapsto ge_0$，故它在单位元的微分为 $A\mapsto Ae_0$。对上式的 $A_u$，像正是 $(0,u)$。若 $h\in SO(n)$，用 $\operatorname{diag}(1,h)$ 和其逆分别从左、右乘 $A_u$。左下块成为 $hu$，右上块成为 $-u^{\mathsf T}h^{-1}=-(hu)^{\mathsf T}$，其余块仍为零，故伴随作用给 $A_{hu}$。

</div>

<div data-mb-solution="rhs02-two-spheres-answer" data-mb-for="rhs02-two-spheres">

**解答 2.2。** 在两个北极组成的基点，切空间是 $\mathbb R^2\oplus\mathbb R^2$，稳定子为 $SO(2)\times SO(2)$，各作用在一项上。若 $b$ 是稳定子不变的内积，用 $(R_\pi,I)$ 作用在两个向量 $(u,0),(0,v)$ 上，第一个向量变号而第二个不变，所以它们的 $b$ 内积为零。因此 $b$ 是两个分量上内积的直和。每个 $SO(2)$ 在其圆上作用传递，利用例 2.2 的极化论证，得到内积为 $\lambda u\cdot u'+\mu v\cdot v'$，其中 $\lambda,\mu>0$。该内积与乘积度量在基点一致，由定理 2.1 的唯一性在整个空间一致。

若 $(1,2)$ 对应的度量是 $(1,1)$ 对应度量的整体倍数，考虑第一个因子的非零向量便要求倍数为 $1$，考虑第二个因子又要求倍数为 $2$，矛盾。

</div>

<div data-mb-solution="rhs02-flat-quotient-answer" data-mb-for="rhs02-flat-quotient">

**解答 2.3。** 对加法作用，固定零陪集的群元素恰为 $\mathbb Z^n$。这个子群离散，Lie 代数为零，故商切空间为 $\mathbb R^n$。加法群交换，其共轭恒等，所以稳定子表示为平凡表示。任意正定内积都可用定理 2.1 搬运。商投影是局部微分同胚，搬运在局部提升里对应普通平移，坐标基向量都映到同样的坐标基向量，因此提升后的矩阵是常数。用 Koszul 公式，常坐标向量场的括号与各度量导数全为零，联络系数为零，曲率也为零。由于这些是商的局部图，商度量平坦。

</div>

<div data-mb-solution="rhs02-positive-affine-obstruction-answer" data-mb-for="rhs02-positive-affine-obstruction">

**解答 2.4。** 取 $h_a=\operatorname{diag}(a,1)$。Lie 代数矩阵写作
$\begin{pmatrix}d&c\\0&0\end{pmatrix}$，其中 $\mathfrak h$ 由 $c=0$ 给出。共轭后矩阵是 $\begin{pmatrix}d&ac\\0&0\end{pmatrix}$，故在 $\mathfrak g/\mathfrak h$ 上为 $c\mapsto ac$。当 $a=2$ 时，任意非零向量的平方范数乘以 $4$，无法保持正定内积。按定理 2.1 没有 $G$ 不变的度量。

若只考虑平移 $x\mapsto x+b$，切空间的坐标向量 $\partial_x$ 总被送到对应点的同一坐标向量。因此 $\langle\partial_x,\partial_x\rangle$ 必须在各点取相同的正值。反过来，任何 $\lambda\,dx^2$ 且 $\lambda>0$ 的度量都保持全部平移。

</div>

<div data-mb-solution="rhs02-normal-metric-horizontal-answer" data-mb-for="rhs02-normal-metric-horizontal">

**解答 2.5。** 在 $e$ 处，$(d\pi)_e$ 将 $V$ 双射到 $T_o(G/H)$，所得商内积正是定义为使这一个映射等距的内积。在 $g$ 处，对 $v,w\in V$ 有

$$
 (d\pi)_g(dL_g)_e v=(d L_g^{G/H})_o(d\pi)_e v .
$$

根据定理 2.1，$dL_g^{G/H}$ 保持商度量，而群上的 $dL_g$ 保持原度量。在两边分别计算内积，都得到 $\langle v,w\rangle_e$。故所限映射等距。若换用 $gh$ 表示同一陪集，搬回 $o$ 后两个切向量被同一个 $(dL_{h^{-1}}^{G/H})_o$ 作用。它对应于 $\operatorname{Ad}_{h^{-1}}$ 在 $V$ 上的限制。这个作用保持 $V$ 及其内积，所以搬运的商内积相同。

</div>
