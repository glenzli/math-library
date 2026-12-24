# 第三十四章　量没有变少，为什么弱极限里却什么都没留下

把一个钟形函数向一点缩拢，峰值越来越高，其他位置却越来越接近零。在 Sobolev 的临界指数，恰好能用升高的峰值补偿变窄的支撑，同时保住梯度能量和函数的临界范数。因此逐点收敛、弱收敛都不足以看见这份量。我们先用一个任意光滑轮廓证明为什么会失去紧性，再引入能达到最优 Sobolev 比例的特殊轮廓。

## 34.1 缩小一倍时，两个量一起不动

设 $d\ge3$，$\Omega\subset\mathbb R^d$ 有界、光滑，$q=2d/(d-2)$，$H_0^1(\Omega)$ 用 $\|\nabla u\|_2$ 作等价范数。取非零 $w\in C_c^\infty(\mathbb R^d)$，固定内部点 $x_0$，对小 $\epsilon>0$ 定义
$$
 w_\epsilon(x)=\epsilon^{-(d-2)/2}w((x-x_0)/\epsilon).
 \tag{34.1}
$$
把变量改为 $y=(x-x_0)/\epsilon$，得到
$$
 \|\nabla w_\epsilon\|_2^2=\|\nabla w\|_2^2,\qquad
 \|w_\epsilon\|_s^s=\epsilon^{d-s(d-2)/2}\|w\|_s^s .
 \tag{34.2}
$$
这里右侧范数在全空间，左侧对充分小 $\epsilon$ 已完全支撑于 $\Omega$。第二项在且仅在 $s=q$ 时恰好不动；$s<q$ 时趋零。

对任意固定 $v\in H_0^1$，$\int\nabla w_\epsilon\cdot\nabla v\to0$：用 Cauchy–Schwarz 约到收缩支撑内的 $\nabla v$ 范数，绝对连续性使它趋零。所以 $w_\epsilon\rightharpoonup0$ 于 $H_0^1$，且几乎处处趋零，却没有 $L^q$ 强收敛子列。这是[第九章的 Sobolev 界](09_sobolev_and_poincare_inequalities.md)不会自动给出的紧性。相反，若把两个能量密度当成测度，在紧支连续测试函数下换元并取极限，
$$
 |\nabla w_\epsilon|^2\,\mathrm dx\rightharpoonup
    \|\nabla w\|_2^2\,\delta_{x_0},\qquad
 |w_\epsilon|^q\,\mathrm dx\rightharpoonup
    \|w\|_q^q\,\delta_{x_0}.
 \tag{34.3}
$$
弱函数极限消失，不代表从能量账上真的损失；这里那份量集中成一个点质量。

## 34.2 有界域的最优常数等于全空间，却不取到

用下列归一来固定最优 Sobolev 常数：
$$
 S=\inf_{0\ne u\in C_c^\infty(\mathbb R^d)}
      \frac{\|\nabla u\|_2^2}{\|u\|_q^2}>0 .
 \tag{34.4}
$$
零延拓与光滑逼近表明，在 $H_0^1(\Omega)$ 中取同样变分商，下确界至少是 $S$。反过来，把任一全空间光滑紧支试探按 (34.1) 塞入某个内球，商保持不变，故下确界恰是 $S$。这个常数不依具体有界域形状。

**命题 34.1（有界域的临界商不取到）。** 不存在非零 $u\in H_0^1(\Omega)$ 达到上述商的下确界。

**证明。** 若存在，可对函数取绝对值并归一 $\|u\|_q=1$，然后零延拓到全空间。它仍在全空间的梯度能量闭包中最优；对任意全空间紧支光滑试探做一阶变分，得到 $-\Delta u=S u^{q-1}$ 的全空间弱式。取一个在 $\overline\Omega$ 附近恒为一的紧支光滑试探。弱式左边为零（$\nabla u$ 在区域外为零，而试探在区域内梯度为零），右边却为 $S\int_\Omega u^{q-1}>0$，矛盾。这里真正排除的是零延拓后的全空间非负解，而不是有界域不能有任何临界方程的解。$\square$

## 34.3 有效率最高的气泡

在全空间，经典的 [Talenti 最优常数定理](https://math.jhu.edu/~js/Math646/talenti.sobolev.pdf) 给出 (34.4) 的极值轮廓。这里只使用其 $p=2$ 版本，取归一化
$$
 U(x)=[d(d-2)]^{(d-2)/4}(1+|x|^2)^{-(d-2)/2}.
 \tag{34.5}
$$
自己求径向 Laplace 也可核对 $-\Delta U=U^{q-1}$。两种积分有限，分部积分给 $\|\nabla U\|_2^2=\|U\|_q^q$；无穷远边界项消失，因为 $U=O(r^{2-d})$、$\partial_r U=O(r^{1-d})$。设公共值为 $A$，由最优商比例 $S=A^{1-2/q}=A^{2/d}$ 得
$$
 \|\nabla U\|_2^2=\|U\|_q^q=S^{d/2}.
 \tag{34.6}
$$
任意放缩平移都保留这两个量和方程，称这样的轮廓为临界气泡。$U$ 不紧支。若要把它放入有界域，令 $\chi$ 在 $x_0$ 近处为一、紧支于域内，取 $v_\epsilon=\chi U_\epsilon$。则被切掉的梯度尾部在缩放坐标中远离零点；另一个误差 $U_\epsilon\nabla\chi$ 在离 $x_0$ 有正距离的固定环上按 $O(\epsilon^{(d-2)/2})$ 变小。因此 $\|\nabla(v_\epsilon-U_\epsilon)\|_2\to0$，也有 $\|v_\epsilon-U_\epsilon\|_q\to0$，(34.6) 的量保留到极限。下一章将说明一份如此大小的能量怎样成为[临界变分序列的紧性阈值](35_brezis_lieb_and_critical_palais_smale_threshold.md)。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　梯度的同尺度改变。** 对 $u_\epsilon=\epsilon^{-\gamma}w((x-x_0)/\epsilon)$，求使 $\|\nabla u_\epsilon\|_2$ 不变的唯一 $\gamma$，以及在此选择下使 $\|u_\epsilon\|_s$ 不变的唯一有限指数 $s$。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　两个测试函数读出同一个浓缩点。** 对 (34.1) 的紧支轮廓，严格证明 (34.3)。解释为什么这不与 $w_\epsilon$ 的弱 $H_0^1$ 极限为零矛盾。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　把临界轮廓代进径向方程。** 直接求 $\Delta(1+r^2)^{-(d-2)/2}$，并计算 (34.5) 的 $\int_{\mathbb R^d} U^q$，答案可用 Beta 或 Gamma 函数写出。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　为什么不能把未切的气泡都当成 $L^2$ 函数。** 对正文的截断 $v_\epsilon$（可取 $0\le\chi\le1$），分别求 $d=3$、$d=4$、$d\ge5$ 时 $\|v_\epsilon\|_2^2$ 的量级，并判定未截断的 $U$ 何时属于 $L^2(\mathbb R^d)$。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　把两个不相交的相同轮廓一起浓缩。** 在两个不同内点放置 (34.1) 的相同非零轮廓，取小尺度到两个支撑完全分离。计算其和的 Sobolev 商与单个轮廓之比；说明两个等量气泡为何不能把商变得更低。

</div>
