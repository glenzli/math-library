# 第二十九章　哪些振荡会让 Hilbert 交换子失去紧性

前一章只问交换误差的能量有没有上界。紧性问的是更细的一件事：假如一批单位能量的信号在越来越小的窗口里集中、向越来越大的窗口摊开，或一路移到视野之外，交换误差的能量是否必然消失？三个方向分别对应于符号的三种振荡。这里不把“消失”理解成符号的点值趋于零，而是用三个尺度族上的平均偏差检验；随后证明恰好这些检验决定能否在 BMO 半范数下用光滑紧支符号逼近。

## 29.1 三种极限和闭包距离

沿用上一章的所有区间平均偏差。定义 $\mathrm{CMO}(\mathbb R)=\overline{C_c^\infty(\mathbb R)}^{\,\mathrm{BMO}}$，即在忽略加常数的半范数下取闭包。全文的 CMO 都用这个定义，不把它与仅要求小区间消失的条件混用。对 $b\in\mathrm{BMO}(\mathbb R)$，记
$$
\begin{aligned}
\omega_s(b)&=\lim_{\delta\downarrow0}\ \sup_{|I|\le\delta}\operatorname{osc}_I(b),\\
\omega_\ell(b)&=\lim_{R\uparrow\infty}\ \sup_{|I|\ge R}\operatorname{osc}_I(b),\\
\omega_f(b)&=\lim_{R\uparrow\infty}\ \sup_{I\cap[-R,R]=\varnothing}\operatorname{osc}_I(b),\\
\Omega(b)&=\max\{\omega_s(b),\omega_\ell(b),\omega_f(b)\}.
\end{aligned}
$$
这些极限由相应上确界的单调性存在。距离记作 $d(b,\mathrm{CMO})=\inf_{h\in\mathrm{CMO}}\|b-h\|_{\mathrm{BMO}}$。

**定理 29.1（闭包的三个尺度条件）。** 有绝对常数 $C$，使
$$
\Omega(b)\le d(b,\mathrm{CMO})\le C\Omega(b).
$$
特别地，三个缺陷都为零恰好刻画 CMO。

**证明（必要性）。** 光滑紧支的 $h$ 在小区间上有 $\operatorname{osc}_I(h)\le\|h'\|_\infty |I|$，在大区间上有 $\operatorname{osc}_I(h)\le 2\|h\|_1/|I|$，在足够远的区间上直接为零。对任意 $h$，
$$
 \bigl|\operatorname{osc}_I(b)-\operatorname{osc}_I(h)\bigr|
 \le\operatorname{osc}_I(b-h).
$$
取相应上确界、极限以及逼近，就得到每个闭包元素三个缺陷为零，并给出距离下界。

### 先消去细尺度

**证明（定理上界，第一步）。** 给定 $\varepsilon>\Omega(b)$，取 $\delta>0$ 使所有长度不超过 $3\delta$ 的区间平均偏差不超过 $\varepsilon$。取光滑非负磨光核 $\rho$，支集于 $[-1,1]$ 且积分为 $1$，置 $\rho_\delta(t)=\delta^{-1}\rho(t/\delta)$ 和 $f=\rho_\delta*b$。我们证明
$$
\|b-f\|_{\mathrm{BMO}}\le C_\rho\varepsilon .
$$
在每个 $x$，从 $f'(x)$ 的卷积积分中减去长度 $2\delta$ 的区间 $J_x=(x-\delta,x+\delta)$ 的均值，这是因为 $\int\rho_\delta'=0$。于是
$$
 |f'(x)|
 \le \|\rho_\delta'\|_\infty \int_{J_x}|b-b_{J_x}|
 \le 2\|\rho'\|_\infty\varepsilon/\delta .
$$
若 $|I|\le\delta$，将 $b-f$ 的偏差分别由 $b$ 的小区间偏差和 $f$ 的导数控制即可。对较长的 $I$，用长度为 $\delta$ 的等间隔格区间 $J$ 覆盖，所有与 $I$ 相交者的总长度不超过 $3|I|$。令 $J^*=J+[-\delta,\delta]$。在 $J$ 上把 $b$ 与 $f$ 都和 $b_{J^*}$ 作比较；因为对 $|t|\le\delta$ 有 $J-t\subset J^*$，
$$
\begin{aligned}
\int_J |b-f|
&\le \int_J |b-b_{J^*}|+\int_{\mathbb R}\rho_\delta(t)\int_{J-t}|b-b_{J^*}|\,dt\\
&\le 2\int_{J^*}|b-b_{J^*}|
\le 6\delta\varepsilon .
\end{aligned}
$$
将这些界相加，再用偏差不超过平均绝对值的两倍，得到不依赖区间的估计。

### 再截去远处，而不引入新的大振荡

**证明（定理上界，第二步）。** 对任何 $I$ 得到
$$
 \operatorname{osc}_I(f)\le\int_{\mathbb R}\rho_\delta(t)\operatorname{osc}_{I-t}(b)\,dt .
$$
这来自交换区间平均与卷积再应用三角不等式。由大区间和远处条件，选 $R>0$ 充分大，使 $f$ 对所有 $|I|\ge R/8$ 以及所有 $I\cap[-R/2,R/2]=\varnothing$ 的偏差都不超过 $\varepsilon$。平移量 $|t|\le\delta$ 有界，故不改变这两个极限的控制。

设 $\chi_R$ 为 $[-R,R]$ 上等于 $1$、$[-2R,2R]$ 外等于 $0$ 的光滑截断，满足 $0\le\chi_R\le1$ 和 $\|\chi_R'\|_\infty\le C/R$。令 $c_R=f_{[-3R,3R]}$。拟用光滑紧支函数 $\chi_R(f-c_R)$ 逼近 $f$；由于常数不计，余项是 $h=(1-\chi_R)(f-c_R)$。

- 若 $|I|\ge R/8$，将 $h$ 拆成 $f-c_R$ 减去 $\chi_R(f-c_R)$。第一项偏差至多 $\varepsilon$；第二项至多 $2|I|^{-1}\int_{[-3R,3R]}|f-c_R|\le96\varepsilon$。
- 若 $\ell=|I|<R/8$ 且不遇过渡带 $R\le |x|\le2R$，则 $h$ 在 $I$ 内或者为零，或者为 $f-c_R$ 且 $I$ 离原点足够远，偏差同样受控。
- 只剩 $\ell<R/8$ 的区间碰到过渡带。其中心 $x_0$ 的绝对值在 $15R/16$ 和 $33R/16$ 之间。从 $I$ 出发固定中心、逐次加倍长度，直到第一次超过或等于 $R/8$，最后的长度小于 $R/4$。链上每个区间都在 $[-3R,3R]$ 内且远离 $[-R/2,R/2]$；相邻均值之差至多 $2\varepsilon$，因为较小区间的长度是较大区间的一半。最后一个均值与 $c_R$ 之差至多 $48\varepsilon$，由整体偏差与长度比给出。因此
$$
  |f_I-c_R|\le C\varepsilon\bigl(1+\log(R/\ell)\bigr).
$$
  将 $h(x)$ 与常数 $(1-\chi_R(x_0))(f_I-c_R)$ 比较，得平均绝对误差不超过
$$
  \operatorname{osc}_I(f)+C(\ell/R)|f_I-c_R|\le C'\varepsilon ,
$$
  其中 $s(1+\log(1/s))$ 在 $0<s\le1$ 上有界。取两倍就控制 $\operatorname{osc}_I(h)$。

综上，$\|h\|_{\mathrm{BMO}}\le C\varepsilon$。加上磨光误差可得 $d(b,\mathrm{CMO})\le C'\varepsilon$。令 $\varepsilon\downarrow\Omega(b)$ 即证上界。这一构造特意在截断前减掉大区间平均：直接把原函数乘截断，可能把一个无关的大常数变成新的过渡带振荡。

## 29.2 紧性：三个尺度都不能留下可测的误差

有界算子 $A$ 的本性范数定义为 $\|A\|_{\mathrm{ess}}=\inf_K\|A-K\|_{2\to2}$，其中 $K$ 遍取紧算子。

**定理 29.2（紧交换子判据）。** 对实值 $b\in\mathrm{BMO}(\mathbb R)$，有绝对常数 $c,C>0$ 使
$$
 c\,\Omega(b)\le\|[M_b,H]\|_{\mathrm{ess}}\le C\,d(b,\mathrm{CMO}).
$$
所以交换子紧当且仅当 $b\in\mathrm{CMO}$。这与 [Uchiyama 的紧交换子工作](https://doi.org/10.2748/tmj/1178230105) 一脉相承。

**证明（充分性和本性范数上界）。** 对紧支 Lipschitz 符号，核
$$
 k(x,y)=\frac{b(x)-b(y)}{\pi(x-y)}
$$
属于 $L^2(\mathbb R^2)$。在 $|x-y|\le1$ 内，Lipschitz 性消除了对角线奇性；非零核的至少一个变量位于某个固定紧区间，因此这一部分的面积有限。在 $|x-y|>1$ 内，同一支集条件加上 $|k(x,y)|\le 2\|b\|_\infty/(\pi|x-y|)$，给出平方可积。用去掉 $|x-y|\le t$ 的核计算截断交换子，少掉一条缩窄对角带内的积分；差核的 $L^2(\mathbb R^2)$ 范数随 $t\downarrow0$ 趋零。同时，对分布形式中出现的光滑测试函数，截断的 Hilbert 变换及其伴随在每个紧集上一致收敛（近处减去测试函数值）。所以核算子确实等于交换子的有界延拓。用矩形简单函数在 $L^2(\mathbb R^2)$ 中逼近 $k$，得到有限秩算子，且算子范数误差不超过核的平方可积误差。因此 $T_b$ 紧。若 $b\in\mathrm{CMO}$，用光滑紧支函数逼近，再由上一章的交换子上界在算子范数下取极限。对一般 $b$，取 $T_h$ 为紧逼近、$h\in\mathrm{CMO}$，对 $\|T_b-T_h\|_{2\to2}$ 再求下确界，得到本性范数上界。

**证明（必要性和本性范数下界）。** 如果某个缺陷大于 $\eta>0$，就有一列区间 $I_j$ 满足 $\operatorname{osc}_{I_j}(b)>\eta$，其长度分别趋零、趋无穷，或者它们逃离所有固定紧集。取上一章分离窗口引理给出的单位向量 $v_j=1_{F_j}/\sqrt{|F_j|}$，其中 $F_j\subset J_j$ 且 $|I_j|/2\le |F_j|\le |I_j|$。在远处情形中，始终把 $J_j$ 取在 $I_j$ 外侧，即朝远离原点的方向。于是
$$
  \|T_b v_j\|_2\ge c\eta, \qquad v_j\rightharpoonup0\text{ 于 } L^2(\mathbb R) .
$$
弱收敛分别由以下事实给出：小时 $\int_{F_j}|g|^2\to0$ 对每个 $g\in L^2$ 成立；大时对紧支有界 $g$ 有 $|\langle v_j,g\rangle|\le\|g\|_1/\sqrt{|F_j|}\to0$，再用稠密性；远时紧支检验最终与 $F_j$ 不相交，再用同样的稠密性。紧算子 $K$ 把有界弱零列变成范数零列：否则取范数保持正下界的子列，再由紧性抽出范数收敛子列，其弱极限只能是零，矛盾。故
$$
 \|T_b-K\|_{2\to2}\ge\limsup_j \|(T_b-K)v_j\|_2\ge c\eta .
$$
先对 $K$ 取下确界，再令 $\eta$ 增至所选缺陷，并对三个缺陷取最大值。本节上下界与第一节合起来还说明，本性范数与到 CMO 的距离在绝对常数内相当。

## 习题

<div data-mb-exercise="ch29-ex01">

**1. 带折角的三角包络。** 对 $b(x)=(1-|x|)_+$，给出交换子核平方积分的有限数值上界，并解释为何 $b$ 有折角不妨碍紧性。

</div>

<div data-mb-exercise="ch29-ex02">

**2. 只有细尺度失效。** 对 $b=1_{(0,1)}$，求三个振荡缺陷。用本章的本性范数下界说明为何它不能被紧算子在范数下任意逼近。

</div>

<div data-mb-exercise="ch29-ex03">

**3. 只有远处失效。** 取任意非零 $\phi\in C_c^\infty((-1,1))$，令 $b(x)=\sum_{k\ge1}\phi(x-2^{k+2})$。证明 $\omega_s(b)=\omega_\ell(b)=0$，但 $\omega_f(b)>0$。说明任一长度为 $L$ 的区间只碰到对数数量的支集。

</div>

<div data-mb-exercise="ch29-ex04">

**4. 只有大尺度失效。** 取 $b(x)=\arctan x$。证明小区间和远处缺陷为零，而 $\omega_\ell(b)=\pi/2$。

</div>

<div data-mb-exercise="ch29-ex05">

**5. 光滑修饰不改本性。** 对任意 $b\in\mathrm{BMO}$，证明加入实常数或光滑紧支函数不改变三个缺陷、到 CMO 的距离以及交换子的本性范数。

</div>

[本章习题解答](SOLUTIONS.md#第二十九章)
