# 第六十五章　Kähler 恒等式：同一个 Laplace 算子如何分成复类型

对一个复流形，$d=\partial+\bar\partial$ 并不自动使它们各自的 Laplace 算子相等，因为求形式伴随时还会微分度量。Kähler 正规坐标能够在一点把这些附加项全部消掉，留下楔乘与收缩的反交换关系。把这些关系代回去，会发现 $\partial$ 与 $\bar\partial$ 的交叉项恰好归零，而不是只能在函数上碰巧相等。

## 65.1　把 Kähler 形式楔上去，再把它收回来

设 $Y$ 为复 $n$ 维 Kähler 流形，采用[第六十四章](64_kahler_potentials_and_normal_coordinates.md)中 $\omega$ 与实 Riemann 度量 $g$ 的规范。复值形式上的内积是 $g$ 诱导的 Hermitian 内积；微分的形式伴随用 $g$ 的体积和紧支撑测试形式定义（没有边界项）。定义 $L\alpha=\omega\wedge\alpha$，记其点态 Hermitian 伴随为 $\Lambda$，所以 $L,\Lambda$ 分别升、降双次数 $(1,1)$。

固定某点并取 Kähler 正规坐标 $z_j$。当 $h=I$ 时，实度量为 $2\sum_j(dx_j^2+dy_j^2)$，对应的 $dz_j,d\bar z_j$ 在复值余切中是单位正交系。记 $E_j,\bar E_j$ 分别为从左楔乘 $dz_j,d\bar z_j$，记各自的伴随为 $I_j,\bar I_j$。在外代数基上，它们满足
$$
   I_jE_k+E_kI_j=\delta_{jk},\qquad
   \bar I_j\bar E_k+\bar E_k\bar I_j=\delta_{jk},\qquad
   I_j\bar E_k+\bar E_k I_j=\bar I_j E_k+E_k\bar I_j=0 .
\tag{65.1}
$$
例如 $I_j$ 删去零个或一个 $dz_j$；若该因子出现在第 $m$ 位，删除时乘 $(-1)^{m-1}$，这正是左楔乘的伴随。依此展开，一对匹配的楔乘和收缩，无论原来有没有该因子，总有一个顺序保留原式；不匹配因子的两个顺序则互抵。

在这点上 $L=i\sum_j E_j\bar E_j$，取伴随时逆转算子次序并共轭 $i$，所以 $\Lambda=-i\sum_j\bar I_j I_j$。定义普通交换子 $[A,B]=AB-BA$。将 (65.1) 代入，一次成对换位即得
$$
                        [\Lambda,E_j]=-i\bar I_j,\qquad
                        [\Lambda,\bar E_j]=i I_j .
\tag{65.2}
$$
例如 $\bar I_j I_j E_j=\bar I_j+E_j\bar I_j I_j$，而指标不等的项换过两个奇算子给正号，故与 $E_j$ 交换；乘上 $-i$ 即第一式。第二式利用 $\bar I_j I_j\bar E_j=-I_j+\bar E_j\bar I_j I_j$。

## 65.2　微分和伴随的交叉恒等式

在局部坐标有 $\partial=\sum_j E_j\partial_{z_j}$ 与 $\bar\partial=\sum_j\bar E_j\partial_{\bar z_j}$。在正规点，诱导内积矩阵和体积密度的一阶导数都为零，因为它们是度量矩阵的光滑函数。于是坐标分部积分在该点给
$$
              \partial^*=-\sum_j I_j\partial_{\bar z_j},\qquad
              \bar\partial^*=-\sum_j\bar I_j\partial_{z_j}.
\tag{65.3}
$$
这里等号是算子在该点的读数，不是整个坐标邻域的常系数公式。具体如对标量系数，$\partial_{z_j}$ 的伴随主部为 $-\partial_{\bar z_j}$，因为内积会复共轭；对形式再将 $E_j$ 换为 $I_j$。分部积分造成的剩余项只含内积矩阵与体积密度的一阶导，在正规点为零。类似地 $\Lambda$ 的坐标系数由内积和 $\omega$ 给出，一阶导在此点为零。故 (65.2)–(65.3) 给
$$
                [\Lambda,\partial]=i\bar\partial^*,\qquad
                [\Lambda,\bar\partial]=-i\partial^* .
\tag{65.4}
$$
任何点都能取这样的坐标，故这是全局算子恒等式，不依赖正规坐标的选择。

## 65.3　Laplace 的三种写法

记 $\Delta_D=D D^*+D^* D$，分别应用于 $D=d,\partial,\bar\partial$。写 $\{A,B\}=AB+BA$。由 (65.4) 和 $\partial^2=0$，
$\{\partial,\bar\partial^*\}=-i\{\partial,[\Lambda,\partial]\}=0$，中间的两项 $\partial\Lambda\partial$ 相抵；同理 $\{\bar\partial,\partial^*\}=0$。而将 $\partial\bar\partial+\bar\partial\partial=0$ 展开可见
$$
       \{\partial,[\Lambda,\bar\partial]\}
         +\{\bar\partial,[\Lambda,\partial]\}=0.
$$
乘上适当符号，借 $\partial^*=i[\Lambda,\bar\partial]$、$\bar\partial^*=-i[\Lambda,\partial]$ 得 $\Delta_\partial=\Delta_{\bar\partial}$。最后将 $d=\partial+\bar\partial$、$d^*=\partial^*+\bar\partial^*$ 代入并删去两组混合项，得到
$$
                      \Delta_d=2\Delta_{\bar\partial}=2\Delta_\partial .
\tag{65.5}
$$
因此 $\Delta_d$ 保持形式类型。若 $Y$ 紧致且无边界，$\langle\Delta_D\alpha,\alpha\rangle=\|D\alpha\|^2+\|D^*\alpha\|^2$，所以 (65.5) 不只化简算子，也说明三种调和条件等价。下文可据此讨论类型分解；这里不由这个算子计算单独断言每个上同调类都已找到调和代表。

## 习题

<div data-mb-exercise="ch65-ex01">

**练习 65.1。** 在一维单位正交复余切空间，用基 $1,dz,d\bar z,dz\wedge d\bar z$ 写出 $\Lambda$ 在这四个基向量上的值。直接在基向量 $1,dz,d\bar z$ 上检查 (65.2) 的两个符号。

</div>

<div data-mb-exercise="ch65-ex02">

**练习 65.2。** 在复维数 $n$ 的点态外代数中，利用每一对 $dz_j,d\bar z_j$ 的占用数，证明 $[\Lambda,L]$ 在 $(p,q)$ 形式上乘标量 $n-p-q$。

</div>

<div data-mb-exercise="ch65-ex03">

**练习 65.3。** 在 $\mathbb C^n$ 使用 $h=I$ 的平坦度量，直接计算函数上的 $\Delta_{\bar\partial}$ 与 $\Delta_d$ 对通常实 Euclidean Laplace 算子 $\Delta_{\mathrm{Eucl}}$ 的系数。将两式用于 $f(z)=\sum_j|z_j|^2$。

</div>

<div data-mb-exercise="ch65-ex04">

**练习 65.4。** 若 $Y$ 是紧致无边界 Kähler 流形，证明每一全局全纯 $p$ 形式是 $d$-闭的，并且非零的这类形式不可能 $d$-恰当。对 $p=0$ 按无负次数形式的约定理解。

</div>

<div data-mb-exercise="ch65-ex05">

**练习 65.5。** 设 $Y$ 紧致无边界、复维数至少二，$\alpha$ 是实的 $d$-调和二形式。证明其三个类型分量分别调和，$(2,0)$ 分量全纯，$(0,2)$ 分量为它的复共轭，而 $(1,1)$ 分量为实形式。不要预设任意二阶上同调类都有这样的代表。

</div>

[本章习题解答](SOLUTIONS.md#第六十五章)
