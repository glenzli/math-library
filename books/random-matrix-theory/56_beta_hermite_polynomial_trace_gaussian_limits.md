# 第五十六章　多项式谱迹的波动：从有限闭路到高斯极限

第九章曾精确计算 GOE 的迹与平方迹，却没有给出一般多项式同时波动的规律。三对角模型使问题变得局部：一条定长闭路只能看见附近有限个独立条目。把围绕均值的随机偏差展开后，一次项的全局和具有常数量级方差，高次项虽然可能改变中心，却不会在中心化后保留同样的波动。

## 56.1　围绕系数均值展开迹

固定 $\beta>0$，取第五十一章的 $n$ 阶 Hermite 三对角阵 $J_n$，并设 $D_n=\mathbb E J_n$。它的对角为零，连接元记为 $\bar b_j$。令 $\xi_j=(J_n)_{jj}$、$\zeta_j=(J_n)_{j,j+1}-\bar b_j$。这些实变量彼此独立且中心化。引理 54.1 与标准高斯矩表明，对每个固定整数 $k\ge1$，
$$
\sup_j\mathbb E|\xi_j|^k+\sup_{j<n}\mathbb E|\zeta_j|^k=O_{k,\beta}(n^{-k/2}).
\tag{56.1}
$$
对于连接元，可先由半径尾界控制 $\chi_d-\sqrt d$ 的绝对矩，再用 Jensen 控制它的均值，同次量级上可换成围绕期望中心化。

**引理 56.1（中心化后的一次近似）。** 对固定实多项式 $f$，记
$$
T_n(f)=\operatorname{Tr} f(J_n)-\mathbb E\operatorname{Tr} f(J_n),\qquad
L_n(f)=\sum_j (f'(D_n))_{jj}\xi_j+2\sum_{j<n}(f'(D_n))_{j,j+1}\zeta_j.
$$
则 $\mathbb E|T_n(f)-L_n(f)|^2=O_{f,\beta}(n^{-1})$。

**证明。** 按线性性只需处理 $f(x)=x^k$；常数情形无波动。写 $E_n=J_n-D_n$。含恰好一个 $E_n$ 的矩阵词在取迹时都等于 $\operatorname{Tr}(kD_n^{k-1}E_n)$ 中的一项，由迹的循环性得其和恰是 $L_n(f)$，其中上、下连接元相同，贡献两次。

将至少含两个 $E_n$ 的词按闭路起点 $i$ 分组，记该组和为 $R_i$。每组只有只依赖于 $k$ 的有限个路径与展开项，对应的所有随机条目都位于距 $i$ 至多 $k+1$ 的位置。$D_n$ 的条目绝对值不超过一，因为 $\bar b_j\le\sqrt{(n-j)/n}$。每个含 $r\ge2$ 个随机因子的乘积，平方期望按 Hölder 与 (56.1) 至多为 $O_{k,\beta}(n^{-r})$（重复使用同一条目也适用），故 $\mathbb E R_i^2=O(n^{-2})$。当 $|i-i'|>2k+2$ 时两组使用不相交的独立条目，协方差为零；其余每对由 Cauchy–Schwarz 界为 $O(n^{-2})$，这些配对的总数为 $O(n)$。因此 $\operatorname{Var}(\sum_i R_i)=O(n^{-1})$。迹的确定零次项与 $\mathbb E\sum_i R_i$ 均在中心化时消去，$\mathbb EL_n(f)=0$，即证结论。证毕。

注意不能以这条引理断言 $\mathbb E\operatorname{Tr}f(J_n)$ 与 $\operatorname{Tr} f(D_n)$ 相差 $o(1)$；控制的是余项减去其期望后的方差，不是余项的期望。

## 56.2　线性项的协方差

令 $u\in[0,1]$，定义两个局部系数
$$
A_f(u)=\frac1{2\pi}\int_0^{2\pi} f'\bigl(2\sqrt{1-u}\cos\theta\bigr)\,d\theta,
\qquad
B_f(u)=\frac1{2\pi}\int_0^{2\pi} f'\bigl(2\sqrt{1-u}\cos\theta\bigr)\cos\theta\,d\theta .
\tag{56.2}
$$
它们分别对应从一处走回原位以及走到相邻位置的路径权重。

**定理 56.2（Hermite 多项式线性统计的联合极限）。** 对任意固定的有限组实多项式，$T_n(f)$ 的联合极限是均值为零的高斯向量，协方差为
$$
C(f,h)=\frac{2}{\beta}\int_0^1\bigl(A_f(u)A_h(u)+B_f(u)B_h(u)\bigr)\,du.
\tag{56.3}
$$
这里允许协方差退化，且原有限维统计的协方差也趋于 (56.3)。

**证明。** 先计算线性项的系数。由 (54.1)，$|\bar b_j-\sqrt{1-j/n}|\le2/\sqrt{\beta n}$；和证明 (54.2) 时一样，一个固定次数路径内的步权与起点 $j/n$ 的常值 $\sqrt{1-j/n}$ 一致接近。避开距端点常数步的起点，这给出 $(f'(D_n))_{jj}-A_f(j/n)\to0$ 的一致估计：对冻结的三对角阵，路径对应 Laurent 多项式 $f'(\sqrt{1-j/n}(z+z^{-1}))$，留在原位就是提取常数项。走到下一位置则提取一次项；因 $z$ 与 $z^{-1}$ 系数对称，等于在单位圆按 $\cos\theta$ 加权积分，所以 $(f'(D_n))_{j,j+1}-B_f(j/n)\to0$ 同样在上述起点上一致成立。所有系数统一有界，因为 $\|D_n\|\le2$。

到下一步，需要知道连接元方差的首项。对 $d\to\infty$，$Y_d=\chi_d^2$ 的 Gamma 特征函数给 $(Y_d-d)/\sqrt{2d}\Rightarrow\mathcal N(0,1)$：取对数并展开 $-\tfrac d2\log(1-2it/\sqrt{2d})-itd/\sqrt{2d}$，线性项抵消，二次项为 $-t^2/2$，余项趋零。又 $Y_d/d\to1$（由其方差为 $2d$），所以
$$
\chi_d-\sqrt d=\frac{Y_d-d}{\sqrt{2d}}\frac{\sqrt{2d}}{\chi_d+\sqrt d}
\Rightarrow\mathcal N(0,1/2).
$$
(54.1) 给统一四阶矩，保证前两阶矩随该分布极限收敛。因此 $\operatorname{Var}\chi_d\to1/2$，且所有正 $d$ 的这些方差受同一上界控制。

由独立性，$\operatorname{Cov}(L_n(f),L_n(h))$ 是两次同位置系数乘积的和。对角项使用 $\operatorname{Var}\xi_j=2/(\beta n)$；连接项使用 $\operatorname{Var}\zeta_j=(\beta n)^{-1}\operatorname{Var}(\chi_{\beta(n-j)})$，还乘两个读出中的因子二。固定 $\varepsilon>0$，在 $j\le(1-\varepsilon)n$ 的区域，后一方差中 $\operatorname{Var}\chi_{\beta(n-j)}\to1/2$ 一致成立，而最后 $\varepsilon n$ 项的总贡献是 $O(\varepsilon)$。因此对固定 $\varepsilon$ 取 Riemann 和极限后让 $\varepsilon\downarrow0$，得到 (56.3)。

对任一个固定多项式，$L_n(f)$ 是一列独立零均值变量的和，每个系数统一有界。由 (56.1)，第三绝对矩之和为 $O(n^{-1/2})$；总方差若趋于正数，即满足 Lyapunov 条件；若总方差趋零，则线性项在 $L^2$ 中趋零。对多项式组的任意实线性组合这样应用中心极限定理，由 Cramér–Wold 得到联合高斯极限；引理 56.1 的 $L^2$ 余项不改变分布或协方差极限。证毕。

例如 $f(x)=x$ 时 $A_f=1,B_f=0$，所以方差趋于 $2/\beta$；$f(x)=x^2$ 时 $A_f=0,B_f=2\sqrt{1-u}$，方差趋于 $4/\beta$。这再次得到 GOE 的两个已知常数。但对更高阶，同奇偶性的不同幂一般相关。下一章改用另一组多项式，使 (56.3) 真正对角化。

## 习题

[查看本章题解](SOLUTIONS.md#第五十六章)

<div data-mb-exercise="ch56-ex01">

**练习 56.1（平方迹中的高次余项）。** 对 $f(x)=x^2$，把 $T_n(f)-L_n(f)$ 完全展开，使用 (56.1) 的第四矩和独立性直接核对方差的数量级。

</div>

<div data-mb-exercise="ch56-ex02">

**练习 56.2（一次迹和三次迹没有独立极限）。** 对 $f(x)=x$、$h(x)=x^3$，求 $A_h,B_h$，算 $C(f,h)$ 和 $C(h,h)$。

</div>

<div data-mb-exercise="ch56-ex03">

**练习 56.3（奇偶性区分两种路径）。** 证明当 $f$ 为偶多项式时 $A_f=0$，当 $f$ 为奇多项式时 $B_f=0$。据此说明任意一个偶多项式谱迹与一个奇多项式谱迹，在联合高斯极限中独立。

</div>

<div data-mb-exercise="ch56-ex04">

**练习 56.4（与 GOE 的有限维中心核对）。** 取 $\beta=1$。由定理 56.2 求 $a(T_n(x))+b(T_n(x^2))$ 的极限分布；若将平方迹改为减 $n$ 而不是减精确期望，极限平均值如何改变？

</div>

<div data-mb-exercise="ch56-ex05">

**练习 56.5（找一个与一次迹不相关的三次组合）。** 对 $h(x)=x^3-3x$，算 $C(x,h)$ 和 $C(h,h)$。说明为什么消去 $C(x,h)$ 并没有使三次组合的高斯波动消失。

</div>
