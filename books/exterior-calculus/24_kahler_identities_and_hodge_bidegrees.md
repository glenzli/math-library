# 第二十四章　为什么 Kähler 度量把调和形式分成两种次数

普通 Hodge 分解只记形式的总次数。在复流形上，一个形式还可按全纯和反全纯方向分别计数，但一般度量不能保证调和代表服从这两项计数。Kähler 条件恰好改变了这一点：在一个点上，把 Kähler 形式的楔乘转成缩并，再同外微分交换，出现的是另一种微分的伴随。计算的符号和归一很要紧，因为三个 Laplace 算子并不全部相等。本章先核对这笔局部账，再用上一章的 Green 算子推出紧流形的全局结论。

## 24.1　局部酉标架和两个交换子

令 $X$ 为复维数 $n$ 的 Kähler 流形。这里使用 Kähler 度量的平行复结构刻画 $\nabla J=0$，其中 $\nabla$ 为 Levi–Civita 联络；在复流形的 Hermitian 度量上这等价于 Kähler 形式 $\omega(x,y)=g(Jx,y)$ 闭，等价的基本证明可参看 [Dominic Joyce, Kähler Geometry](https://people.maths.ox.ac.uk/~joyce/KahlerGeom2022/KG3%2B4.pdf)。将微分形式复化为 $\Omega^{p,q}$，并按相应双次数有 $d=\partial+\bar\partial$。由 $d^2=0$ 的各双次数分量，$\partial^2=\bar\partial^2=0$ 且 $\partial\bar\partial+\bar\partial\partial=0$。伴随符号 $D^*$ 指形式 $L^2$ 伴随。

在一点取局部酉标架 $Z_j$，对偶 $(1,0)$ 形式记 $\vartheta_j$，可令标架的一阶协变导数在该点为零：从该点以测地线平行移动，由 $\nabla J=0$ 保持复类型和酉性。按单位归一有 $\omega=i\sum_j\vartheta_j\wedge\bar\vartheta_j$；例如实正交的一对 $dx,dy$ 对应 $\vartheta=(dx+i\,dy)/\sqrt2$，便有 $i\vartheta\wedge\bar\vartheta=dx\wedge dy$。记 $e_j,\bar e_j$ 为对这两种形式的左楔乘，$\iota_j,\bar\iota_j$ 为相应的 Hermitian 伴随缩并。则同类型的楔乘与缩并满足 $\iota_j e_\ell+e_\ell\iota_j=\delta_{j\ell}I$，不同类型反交换。

**命题 24.1（Kähler 交换恒等式）。** 设 $L$ 是与 $\omega$ 楔乘、$\Lambda=L^*$。则
$$
[\Lambda,\partial]=i\bar\partial^*,\qquad
[\Lambda,\bar\partial]=-i\partial^* .
\tag{24.1}
$$

**证明。** 在上述标架下，$\Lambda=-i\sum_j\bar\iota_j\iota_j$。将一个楔乘穿过这对缩并，得到
$$
[\Lambda,e_j]=-i\bar\iota_j,\qquad
[\Lambda,\bar e_j]=i\iota_j .
$$
因为 $\omega$ 平行，$\Lambda$ 也平行。联络无挠，故在该点
$$
\partial=\sum_j e_j\nabla_{Z_j},\qquad
\bar\partial=\sum_j\bar e_j\nabla_{\bar Z_j}.
$$
取形式伴随时，楔乘换成缩并，导数换向并取负号；在标架一阶导数为零的点，系数导数与散度修正消失。因此 $\bar\partial^*=-\sum_j\bar\iota_j\nabla_{Z_j}$、$\partial^*=-\sum_j\iota_j\nabla_{\bar Z_j}$。逐个代入上面的楔乘交换子，即得两式。点是任取的，所以是算子恒等式。$\square$

## 24.2　两个混合项消失，三个 Laplace 算子对齐

记 $\{A,B\}=AB+BA$，并令 $\Delta_D=\{D,D^*\}$。由式 (24.1)，$\bar\partial^*=-i[\Lambda,\partial]$，所以
$$
\{\partial,\bar\partial^*\}=-i\{\partial,[\Lambda,\partial]\}=0.
$$
展开右边，两项 $\partial\Lambda\partial$ 相消，余下含 $\partial^2$；故确实为零而非仅在闭形式上为零。同理 $\{\bar\partial,\partial^*\}=0$。再将 $\partial^*=i[\Lambda,\bar\partial]$ 代入，结合同一个反交换恒等式，得到
$$
\{\partial,[\Lambda,\bar\partial]\}
+\{\bar\partial,[\Lambda,\partial]\}
=[\Lambda,\partial\bar\partial+\bar\partial\partial]=0 .
$$
因此 $\Delta_\partial=\Delta_{\bar\partial}$。将 $d=\partial+\bar\partial$ 和相应伴随展开，利用两个已经消失的混合项，得
$$
\Delta_d=2\Delta_{\bar\partial}=2\Delta_\partial .
\tag{24.2}
$$
特别地，$\Delta_d$ 保每个双次数空间。这里使用了两个独立事实：等式的比例系数为二，而混合项各自为零。

## 24.3　从算子恒等式得到 Hodge 双次数

设 $X$ 紧且无边界，记 $\Pi$ 为调和投影，$G$ 为[第二十三章](23_compact_hodge_decomposition_via_energy_and_green_operator.md)的 $\Delta_d$ Green 算子，均按总次数理解。因该 Laplace 算子保双次数、不同双次数正交，$\Pi$ 及 $G$ 也保双次数，后一结论用零调和分量的解的唯一性。$\partial,\bar\partial$ 及其伴随和对应的 $\Delta_D$ 交换，这是 $D^2=0$ 及 $(D^*)^2=0$ 的展开；由 (24.2) 它们也与 $\Delta_d$ 交换。调和形式被这些微分和伴随消去，故这些算子保调和核的正交补。再由 Green 方程的唯一性，它们与 $G$ 在相应次数之间交换。

**定理 24.2（Hodge 分解）。** 在紧 Kähler 流形上，
$$
H^k_{\rm dR}(X;\mathbb C)\simeq
\bigoplus_{p+q=k}H^{p,q}_{\bar\partial}(X),
\qquad
H^{p,q}_{\bar\partial}(X)
=\frac{\ker(\bar\partial:\Omega^{p,q}\to\Omega^{p,q+1})}
       {\bar\partial\Omega^{p,q-1}} .
$$
共轭交换其中的 $(p,q)$ 与 $(q,p)$，故 $h^{p,q}=h^{q,p}$，奇数总次数的 Betti 数为偶数。

**证明。** 若 $\alpha$ 为 $\bar\partial$-闭的 $(p,q)$ 形式，则 $\bar\partial G\alpha=0$，由 (24.2) 有
$$
\alpha-\Pi\alpha=2\Delta_{\bar\partial}G\alpha
=2\bar\partial\bar\partial^*G\alpha .
$$
故每个 Dolbeault 类都有同双次数调和代表；调和与 $\bar\partial$-恰当正交，代表唯一。普通 Hodge 定理给 de Rham 类的唯一调和代表；由于 Laplace 算子保双次数，每个调和总次数形式可按双次数拆为调和形式，得到直和。复共轭与实算子 $\Delta_d$ 交换，又交换双次数，所以给维数对称。奇数总次数没有 $p=q$ 的分量，故其维数由成对相等的数相加。$\square$

**例 24.3（平直复环面）。** 对平直的 $\mathbb C^n/\Gamma$，以常值复坐标形式写调和形式，其每个系数都是环面上的调和函数，故为常值。理由是平直 Laplace 算子逐系数作用，且连通紧流形的调和函数由能量恒等式为常值。于是有 $h^{p,q}=\binom np\binom nq$。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 在一个酉坐标对上，算 $\Lambda(\vartheta\wedge\bar\vartheta)$、$[\Lambda,e](\bar\vartheta)$ 和 $[\Lambda,\bar e](\vartheta)$，检查两种符号。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 对标准平直复环面 $\mathbb C/(\mathbb Z+i\mathbb Z)$ 上的 $f(x,y)=e^{2\pi i(mx+ny)}$，求 $\Delta_{\bar\partial} f$ 与 $\Delta_d f$。若把 $f$ 乘以常值形式 $d\bar z$，特征值是否改变？

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 给出复维数二的平直复环面的 $h^{p,q}$ 表和全部 Betti 数，说明各总次数的维数如何从表中得到。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 给定紧连通的亏格 $g$ 黎曼曲面，其 $b_1=2g$。说明任意 Hermitian 度量在此处是 Kähler 的，并计算四个 $h^{p,q}$。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 在正复维数紧 Kähler 流形上，证明 $\omega$ 调和且 $[\omega]^n\ne0$；说明为何不需要假定任意调和形式的楔积仍是调和形式。

</div>
