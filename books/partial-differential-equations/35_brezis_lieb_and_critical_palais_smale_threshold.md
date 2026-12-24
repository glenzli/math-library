# 第三十五章　若能量不够一整个气泡，近似临界点还能逃掉吗

前一章看见，临界 Sobolev 的序列可以把有限的能量全部缩进一个点。寻找临界方程的解时，手里常常只有一列能量几乎不再下降的函数，不能靠一个普通弱极限就宣告找到了强极限。本章先把弱极限和剩余量各自的能量分开，再看方程是否允许留下一小片任意大小的余量。结论是：在这里，非零余量至少得带走一整个气泡的能量。

## 35.1 不把弱极限的非线性范数重新算一遍

**引理 35.1（Brézis–Lieb 分裂）。** 若 $1<p<\infty$，$u_j\to u$ 几乎处处，而且 $(u_j)$ 在 $L^p$ 中有界，则
$$
 \int |u_j|^p-\int |u_j-u|^p\ \longrightarrow\ \int |u|^p.
 \tag{35.1}
$$
这是 [Brézis 与 Lieb 的原始分裂结果](https://doi.org/10.1090/S0002-9939-1983-0699419-3) 在幂函数时的形式。

**证明。** 写 $w_j=u_j-u$。由幂函数差的基本估计及 Young 不等式，对任一 $\delta>0$，
$$
 \bigl||a+b|^p-|a|^p\bigr|\le\delta |a|^p+C_\delta |b|^p.
$$
定义 $g_j=\bigl||w_j+u|^p-|w_j|^p-|u|^p\bigr|$。则 $(g_j-\delta |w_j|^p)_+\le (C_\delta+1)|u|^p$，且几乎处处趋零，因为 $w_j\to0$。支配收敛给 $\limsup\int g_j\le\delta\sup_j\|w_j\|_p^p$，让 $\delta$ 下降至零即证。$\square$

梯度能量的分裂要简单得多：对 $u_j\rightharpoonup u$ 于 $H_0^1$，交叉项 $(\nabla u,\nabla(u_j-u))$ 本来就趋零。难以仅凭弱收敛拆开的，是 $|u_j|^q$ 的非线性积分。

## 35.2 恰好一个气泡能量的阈值

设 $d\ge3$、$\Omega$ 有界光滑、$q=2d/(d-2)$，且 $0\le\lambda<\lambda_1(\Omega)$，其中 $\lambda_1$ 为第一 Dirichlet 特征值。定义
$$
 J(u)=\frac12\bigl(\|\nabla u\|_2^2-\lambda\|u\|_2^2\bigr)
          -\frac1q\|u\|_q^q,\qquad u\in H_0^1(\Omega).
 \tag{35.2}
$$
其临界点满足 $-\Delta u=\lambda u+|u|^{q-2}u$。称 $(u_j)$ 是水平 $c$ 的 Palais–Smale 序列，当 $J(u_j)\to c$ 且 $\|J'(u_j)\|_{H^{-1}}\to0$。

**定理 35.2（低于一份气泡能量的紧性）。** 记 $S$ 为[上一章 (34.4)](34_critical_sobolev_bubbles_and_loss_of_compactness.md) 的最优常数。若 $c<S^{d/2}/d$，则水平 $c$ 的每条 Palais–Smale 序列有 $H_0^1$ 强收敛子列。

**证明。** 先用精确恒等式
$$
 J(u_j)-\frac1qJ'(u_j)[u_j]
   =\frac1d\bigl(\|\nabla u_j\|_2^2-\lambda\|u_j\|_2^2\bigr).
$$
右边由 $\lambda<\lambda_1$ 下界为正倍数的 $\|\nabla u_j\|_2^2$，左边是有界常数加 $o(\|\nabla u_j\|_2)$，所以序列有界。取子列弱收敛到 $u$，由 Rellich 强收敛于 $L^2$，并在子列上几乎处处收敛。函数 $|u_j|^{q-2}u_j$ 在 $L^{q/(q-1)}$ 中有界、几乎处处趋向对应的 $u$；用有界试探先由一致可积性取极限，再用 $L^q$ 中的稠密性，得到弱收敛。因此 $J'(u)=0$。

写 $w_j=u_j-u$。再取一子列令 $\|\nabla w_j\|_2^2\to a\ge0$。分别用 $u_j,u$ 测试各自的导数式后相减，用 $L^2$ 的强收敛、梯度平方分裂与 (35.1)，得到 $\|w_j\|_q^q\to a$。由 Sobolev 变分商，
$$
 a\ge S a^{2/q},\qquad
 c=J(u)+\left(\frac12-\frac1q\right)a=J(u)+\frac{a}{d}.
$$
若 $a>0$，则 $a\ge S^{d/2}$。又 $J'(u)[u]=0$ 给 $J(u)=\|u\|_q^q/d\ge0$，故 $a>0$ 会逼出 $c\ge S^{d/2}/d$。在定理的水平约束下只能有 $a=0$，即沿该子列强收敛。$\square$

紧性阈值是一条条件式：例如山路理论能给一个 Palais–Smale 序列时，还必须另外证明它确实处在阈值之下，不能从本定理直接宣称每个 $\lambda$ 都找到一个非零解。相应临界方程的经典存在性问题见 [Brézis 与 Nirenberg](https://doi.org/10.1002/cpa.3160360405)。

## 35.3 等于阈值时，截断气泡确实能逃掉

取上一章的 $v_\epsilon=\chi U_\epsilon$，其中 $0\le\chi\le1$，在某个内部点的邻域为一。由 (34.6) 和截断估计，
$$
 \|\nabla v_\epsilon\|_2^2\to S^{d/2},\qquad
 \|v_\epsilon\|_q^q\to S^{d/2},\qquad
 v_\epsilon\to0\ \text{于 }L^2 .
$$
最后一项可由有界域上的 Rellich 加弱零收敛得到，也可直接做径向积分。计算方程余项：
$$
 -\Delta v_\epsilon-\lambda v_\epsilon-v_\epsilon^{q-1}
 =(\chi-\chi^{q-1})U_\epsilon^{q-1}
   -2\nabla\chi\cdot\nabla U_\epsilon-(\Delta\chi)U_\epsilon-\lambda v_\epsilon .
 \tag{35.3}
$$
前三项支撑在与浓缩点相隔正距离的固定区域，其 $L^2$ 范数趋零；最后一项也在 $L^2$ 中趋零。因此 $J'(v_\epsilon)\to0$ 于 $H^{-1}$，$J(v_\epsilon)\to S^{d/2}/d$，而梯度范数并未趋零。这给出阈值处真会失去紧性的序列，不只是能量估计可能不够强的猜测。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　把分裂估计中的任意小系数写出来。** 对 $p>1$，由均值不等式和 Young 不等式证明引理里的 $\bigl||a+b|^p-|a|^p\bigr|\le\delta|a|^p+C_\delta|b|^p$。解释为什么要先取正部再用支配收敛。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　临界序列的有界性不必另设。** 将定理证明中的能量恒等式写成关于 $X_j=\|\nabla u_j\|_2$ 的标量不等式，证明它统一有界，并指出 $\lambda<\lambda_1$ 具体在何处给出正系数。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　变号解至少要付两份能量。** 令 $\lambda=0$。若非零临界点 $u$ 的正部、负部都非零，用二者测试方程，证明 $J(u)\ge2S^{d/2}/d$。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　让两个气泡不共享支撑。** 在两个不同内部点分别截断一个同样尺度的气泡，并令截断支撑互不相交。证明其和是一条水平为 $2S^{d/2}/d$ 的 Palais–Smale 序列；它的能量和弱极限分别是什么？

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　为什么山路高度是另一个需要估计的量。** 取 $0\le\lambda<\lambda_1$，证明 $J$ 在某个以零为中心的小梯度范数球面上有严格正的下界，但沿任一非零射线 $tu$ 终将为负。若山路构造给一条水平 $c$ 的临界序列，还需核实哪个不等式才能用定理 35.2 得非零解？

</div>
