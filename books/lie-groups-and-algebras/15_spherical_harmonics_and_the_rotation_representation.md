# 第十五章　在球面上看见三维旋转的全部不可约表示

一次坐标函数在球面上组成一个三维旋转表示，二次函数则混着一个常数和五个方向分量。要分开它们，不能只看多项式次数：平方半径在球面上恒等于一。先在三维空间剥去平方半径因子，再把剩下的调和多项式限制到球面，就能给每个不可约表示找到一份明确、完整的函数模型。

## 15.1　先在空间中剥掉平方半径

令 $P_\ell$ 为变量 $X,Y,Z$ 上复系数的 $\ell$ 次齐次多项式空间，负次数时取零空间。记 $r^2=X^2+Y^2+Z^2$、$\Delta=\partial_X^2+\partial_Y^2+\partial_Z^2$，并令
$$
\mathcal H_\ell=\ker(\Delta:P_\ell\to P_{\ell-2}).
$$
$\mathcal H_\ell$ 的元素称为齐次调和多项式。群 $G=\operatorname{SO}(3)$ 的作用约定为 $(g\cdot f)(\xi)=f(g^{-1}\xi)$。因正交变换保持平方半径，并使 Hessian 的迹不变，$r^2$ 和算子 $\Delta$ 都与这一旋转作用相容。

**命题 15.1（调和分解）。** 对每个整数 $\ell\ge0$，有唯一分解
$$
P_\ell=\bigoplus_{j=0}^{\lfloor\ell/2\rfloor}(r^2)^j\mathcal H_{\ell-2j}.
\tag{15.1}
$$
特别地，$\dim_{\mathbb C}\mathcal H_\ell=2\ell+1$。

**证明。** 若 $h\in\mathcal H_d$，Euler 齐次公式给 $(X\partial_X+Y\partial_Y+Z\partial_Z)h=dh$。对 $j\ge1$，将乘积 Laplace 公式用在 $(r^2)^j h$ 上：$\Delta (r^2)^j=2j(2j+1)(r^2)^{j-1}$，梯度交叉项是 $4jd(r^2)^{j-1}h$，而 $\Delta h=0$。故
$$
\Delta\bigl((r^2)^j h\bigr)
=2j(2d+2j+1)(r^2)^{j-1}h.
\tag{15.2}
$$
$\ell=0,1$ 时 Laplace 算子恒为零，结论立即成立。对 $\ell\ge2$，假设已经分解 $P_{\ell-2}$。把 (15.2) 用到其中每个分量，得到 $\Delta:r^2P_{\ell-2}\to P_{\ell-2}$ 逐个对应分量乘一个非零标量，因而是同构。对任何 $f\in P_\ell$，可以在 $r^2P_{\ell-2}$ 中唯一找到 $Q$ 使 $\Delta Q=\Delta f$，故 $f-Q$ 属于 $\mathcal H_\ell$。这同时证明存在性和直和性，再展开 $P_{\ell-2}$ 得 (15.1)。数齐次单项式有 $\dim P_\ell=\binom{\ell+2}{2}$，减去 $\dim P_{\ell-2}=\binom{\ell}{2}$ 得 $2\ell+1$，低两次也符合。关于同一分解的标准写法，可对照 [Richard Montgomery 的球谐讲义](https://people.ucsc.edu/~rmont/classes/LieGpsW2017/lectures/SphericalHarmonics.pdf)。

## 15.2　限制到球面，不可约类型没有变

令 $S^2$ 为实三维的单位球面，以 $\mathscr Y_\ell$ 记 $\mathcal H_\ell$ 在 $S^2$ 上的限制所组成的空间。限制是单射：在单位球面上为零的齐次多项式，沿每条非零射线也为零，所以就是零多项式。$G$ 的作用与限制相容。

**定理 15.2（球谐给出不可约表示）。** $\mathscr Y_\ell$ 是[第十四章](14_clebsch_gordan_through_binary_polynomials.md)的 $U_\ell$，即拉回 $\operatorname{SU}(2)$ 后成为 $V_{2\ell}$ 的不可约表示。若 $\Delta_{S^2}$ 为球面的角向 Laplace 算子，则
$$
\Delta_{S^2}\psi=-\ell(\ell+1)\psi\qquad(\psi\in\mathscr Y_\ell).
\tag{15.3}
$$

**证明。** 记 $u=X+iY$、$v=X-iY$。绕 $Z$ 轴转角 $\phi$ 时，按逆变换的函数作用，$u,v,Z$ 的权依次为 $-1,1,0$，即分别乘 $e^{-i\phi},e^{i\phi},1$。故 $P_\ell$ 的各权都在 $[-\ell,\ell]$ 内。$v^\ell$ 的两项二阶导互相抵消，所以在 $\mathcal H_\ell$ 中提供了一个权 $\ell$ 的向量。[第九章](09_compact_group_averaging_and_schur_orthogonality.md)的平均内积给 $\mathcal H_\ell$ 一个不可约直和分解。[第十一章](11_su2_class_integration_and_characters.md)的特征标公式和双覆盖说明 $U_d$ 的圆周权是从 $-d$ 到 $d$ 的所有整数。因此某个不可约块必须容纳权 $\ell$，其指标不小于 $\ell$；又不能超出 $P_\ell$ 的权界，故就是 $U_\ell$。它已有维数 $2\ell+1$，等于整个 $\mathcal H_\ell$，所以不存在其他块。

为计算角向 Laplace 算子，可对 $S^2$ 上的光滑函数 $\psi$ 作径向常值延拓 $\widetilde\psi(\xi)=\psi(\xi/|\xi|)$，并以 $\Delta\widetilde\psi$ 在 $S^2$ 上的限制给出 $\Delta_{S^2}\psi$。二阶导的缩放律给 $\Delta\widetilde\psi(r\omega)=r^{-2}\Delta_{S^2}\psi(\omega)$，径向导数为零给 $\nabla r^\ell$ 与 $\nabla\widetilde\psi$ 的点积为零，且 $\Delta r^\ell=\ell(\ell+1)r^{\ell-2}$（只在 $r>0$ 上用）。对调和延拓 $r^\ell\widetilde\psi$ 用乘积公式，得到 $0=r^{\ell-2}(\ell(\ell+1)\psi+\Delta_{S^2}\psi)$，即 (15.3)。

## 15.3　一个随着次数集中的多项式核补足球面空间

取归一化面积测度 $\sigma(S^2)=1$，$L^2(S^2,\sigma)$ 上用内积 $\langle f,h\rangle=\int f\overline h\,d\sigma$。旋转保面积，因此不同 $\mathscr Y_\ell$ 正交：投到一个有限维子空间 $\mathscr Y_\ell$ 的正交投影与旋转交换，其在另一个不同不可约空间上的限制，由 Schur 引理只能为零。

还需说明它们的有限和稠密。对非负整数 $n$ 定义
$$
K_n(\xi,\omega)=(n+1)\left(\frac{1+\xi\cdot\omega}{2}\right)^n,
\qquad T_nf(\xi)=\int_{S^2}K_n(\xi,\omega)f(\omega)\,d\sigma(\omega).
$$
对给定的单位向量 $\xi$，球面坐标中的 $\xi\cdot\omega$ 在 $[-1,1]$ 上具有密度 $1/2$：把 $\xi$ 转到北极，面积项是 $\sin\theta\,d\theta\,d\phi$，代入 $t=\cos\theta$ 即得。因此 $K_n$ 非负且积分为 $1$。若 $|\xi-\omega|\ge\delta$，其中 $0<\delta<2$，有 $(1+\xi\cdot\omega)/2\le 1-\delta^2/4$，故这部分的积分质量至多为 $(n+1)(1-\delta^2/4)^n$，一致地趋向零。对连续 $f$，先用一致连续性选 $\delta$，再把 $T_nf(\xi)-f(\xi)$ 的积分分成此半径以内与以外，外侧的被积函数差用 $2\|f\|_\infty$ 控制，就得 $T_nf$ 一致收敛到 $f$。

展开有限次幂可见 $T_nf$ 是一个 $\xi$ 的多项式在球面的限制。它的各齐次部分由 (15.1) 分解，而限制到球面后 $r^2=1$，故它属于有限个 $\mathscr Y_\ell$ 的和。连续函数在 $L^2$ 中稠密：对可测集，用归一化面积的正则性取内紧集、外开集，使差集面积任意小，再用到两个不交闭集的距离构造在内紧集为一、外开集外为零的连续函数，就能近似指标函数；有限线性组合逼近简单函数，后者稠密。于是
$$
L^2(S^2,\sigma)=\widehat{\bigoplus_{\ell\ge0}}\mathscr Y_\ell ,
$$
其中帽号指取完备化，不声称每个平方可积函数只用有限个分量。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 用 (15.1) 将 $Z^2$ 和 $Z^3$ 各分解成一个最高次数的调和部分与平方半径乘较低次多项式的部分，直接用二阶导核对系数。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 给 $\mathcal H_2$ 写一组由实系数多项式构成的复向量空间基；再改用 $u=X+iY,v=X-iY$ 写一组绕 $Z$ 轴旋转的权基，列出五个权。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 直接计算 $T_1$ 在常数与一次坐标函数上的作用。它是不是到 $\mathscr Y_0\oplus\mathscr Y_1$ 的正交投影？用一个坐标函数给出判断。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 令 $f=Z$、$h=Z^2-r^2/3$。求球面上 $fh$ 的两个球谐分量，并用第十四章的张量分解解释：虽然 $U_1\otimes U_2$ 含有 $U_2$，为什么球面上的逐点乘法不会保留它？

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 取 $\mathscr Y_\ell$ 的一组正交归一基 $e_1,\ldots,e_{2\ell+1}$，令 $Q_\ell(\xi,\omega)=\sum_j e_j(\xi)\overline{e_j(\omega)}$。证明它是投到 $\mathscr Y_\ell$ 的积分核，与所选基无关；求其对角值，以及 $\ell=1$ 时的显式公式。

</div>
