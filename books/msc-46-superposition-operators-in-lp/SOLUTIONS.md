# 习题解答

## 降低积分指数

<div data-mb-solution="superposition-multiplier-extremizer-answer" data-mb-for="superposition-multiplier-extremizer">

**1.1** Hölder 不等式给出 $\|xh\|_2\le\|x\|_4\|h\|_4=5^{-1/4}\|h\|_4$。取 $h(x)=x$，其 $L^4$ 范数是 $5^{-1/4}$，而 $\|x h\|_2=(\int_0^1 x^4\,dx)^{1/2}=5^{-1/2}$。比值为 $5^{-1/4}$，故这正是算子范数，且在该输入处取得。

</div>

<div data-mb-solution="superposition-sin-l4-l2-answer" data-mb-for="superposition-sin-l4-l2">

**1.2** Taylor 积分余项与 $|\sin''|\le1$ 给出逐点界
$$
|\sin(u+h)-\sin u-(\cos u)h|\le |h|^2/2 .
$$
因此其 $L^2$ 范数不超过 $\|h\|_4^2/2$。乘以 $\cos u$ 是从 $L^4$ 到 $L^2$ 的有界映射，由余项界得它就是 $DF(u)$。此外 $|\cos s-\cos t|\le |s-t|$，故
$\|[DF(u)-DF(v)]h\|_2\le\|u-v\|_4\|h\|_4$，导数连续。

</div>

<div data-mb-solution="superposition-square-map-answer" data-mb-for="superposition-square-map">

**1.3** 对每个 $u\in L^p$，$\|u^2\|_{p/2}=\|u\|_p^2$，所以逐点平方确实落在目标空间。恒等式 $(u+h)^2-u^2=2uh+h^2$ 给出候选导数 $h\mapsto2uh$；由 Hölder，其范数不超过 $2\|u\|_p$。余项范数 $\|h\|_p^2$ 是 $o(\|h\|_p)$，而导数差的范数不超过 $2\|u-v\|_p$。故 $F$ 为 $C^1$，且 $DF(u)h=2uh$。

</div>

<div data-mb-solution="superposition-absolute-value-answer" data-mb-for="superposition-absolute-value">

**1.4** 点态反三角不等式与 $[0,1]$ 上的嵌入给出 $\||u|-|v|\|_q\le\|u-v\|_q\le\|u-v\|_p$。在原点沿常函数 $1$ 的差商为常数 $|t|/t$，没有两侧极限，故不存在 Fréchet 导数。

在非零常值 $c$，候选导数是 $h\mapsto\operatorname{sgn}(c)h$。若 $|h|\le |c|$，则 $c+h$ 不跨过零，点态余项为零；若 $|h|>|c|$，余项绝对值不超过 $2|h|$。在该集合上 $|h|^q\le |c|^{q-p}|h|^p$，故余项范数不超过 $2|c|^{1-p/q}\|h\|_p^{p/q}=o(\|h\|_p)$。这证明了所给导数。

</div>

<div data-mb-solution="superposition-subsequence-continuity-answer" data-mb-for="superposition-subsequence-continuity">

**1.5** 记 $1/r=1/q-1/p$，$E_R=\{|u|>R\}$，并令 $\omega_R(\delta)$ 为 $g'$ 在 $[-R-1,R+1]$ 上的连续模。因 $u$ 几乎处处有限且总测度有限，$\mu(E_R)\to0$。在 $E_R$ 上逐点余项至多 $2M|h|$，其 $L^q$ 范数不超过 $2M\mu(E_R)^{1/r}\|h\|_p$。在 $E_R^c\cap\{|h|\le\delta\}$ 上，取 $0<\delta\le1$，从 $u$ 到 $u+h$ 的线段未离开所选紧区间，故余项范数至多 $\omega_R(\delta)\mu(\Omega)^{1/r}\|h\|_p$。余下集合上的范数不超过 $2M\delta^{1-p/q}\|h\|_p^{p/q}$。把三部分相加并除以 $\|h\|_p$；先让 $R$ 足够大，再缩小 $\delta$，最后令 $\|h\|_p\to0$。归一化余项归零，故 $D\mathcal N_g(u)h=g'(u)h$。

</div>

## 同指数与脉冲

<div data-mb-solution="same-exponent-sine-spikes-answer" data-mb-for="same-exponent-sine-spikes">

**2.1** 对固定 $h$，$\sin(th)/t$ 逐点趋于 $h$，且差的绝对值至多 $2|h|$，支配收敛给出 $L^p$ 收敛，方向导数为 $h$。取 $h_\varepsilon=\pi1_{(0,\varepsilon)}$，则 $\|h_\varepsilon\|_p=\pi\varepsilon^{1/p}\to0$，而 $\sin h_\varepsilon=0$。余项为 $-h_\varepsilon$，范数比值恒等于一。

</div>

<div data-mb-solution="same-exponent-smooth-not-affine-answer" data-mb-for="same-exponent-smooth-not-affine">

**2.2** $g'(s)=s/\sqrt{1+s^2}$ 满足 $|g'|\le1$，因此 $|g(u)-g(v)|\le|u-v|$。$g(0)=1$ 可积于这个有限测度空间，故该算子确实从 $L^p$ 映入自身并为 $1$-Lipschitz。在任意 $u$ 对固定 $h$ 的差商逐点趋于 $g'(u)h$，差的绝对值至多 $2|h|$，从而在 $L^p$ 收敛。$g'$ 在 $0$ 和 $1$ 的值不同，因此 $g$ 不仿射；由定理 2.1，逐点算子在任何基点都不可能 Fréchet 可微。

</div>

<div data-mb-solution="same-exponent-counting-tanh-answer" data-mb-for="same-exponent-counting-tanh">

**2.3** 由 $(\tanh s)'=1-\tanh^2 s$ 得 $|\tanh s|\le|s|$，所以 $\tanh$ 逐坐标保 $\ell^p$。再对 $\tanh s-s$ 积分，有
$$
|\tanh s-s|\le\int_0^{|s|}\tanh^2 r\,dr\le |s|^3/3 .
$$
因此 $\|\tanh h-h\|_p\le\tfrac13\|h\|_\infty^2\|h\|_p\le\tfrac13\|h\|_p^3$。恒等算子有界，三次余项证明它就是零处的 Fréchet 导数。

</div>

<div data-mb-solution="same-exponent-finitely-many-atoms-answer" data-mb-for="same-exponent-finitely-many-atoms">

**2.4** 令 $m_*=\min_i\mu_i>0$。对每个 $i$，$\mu_i|h_i|^p\le\|h\|_p^p$，故 $\max_i|h_i|\le m_*^{-1/p}\|h\|_p$。设 $\omega$ 是 $g'$ 的连续模。逐坐标的一元余项给出
$$
\|\mathcal N_g(u+h)-\mathcal N_g(u)-g'(u)h\|_p
\le \omega(m_*^{-1/p}\|h\|_p)\|h\|_p.
$$
乘子 $h\mapsto g'(u)h$ 有界，以上说明它是导数；把 $h$ 换成 $u-v$ 估计乘子系数差，得 $\|D\mathcal N_g(u)-D\mathcal N_g(v)\|\le\omega(m_*^{-1/p}\|u-v\|_p)$。因此逐点算子为 $C^1$。在最小质量原子上取非零值便能达到幅值控制的比例，所以常数恰为 $m_*^{-1/p}$，并会随 $m_*\downarrow0$ 而趋于无穷。

</div>

<div data-mb-solution="same-exponent-vanishing-atom-weights-answer" data-mb-for="same-exponent-vanishing-atom-weights">

**2.5** 各原子质量之和为一，常值 $u=s$ 属于该空间，$\mathcal N_g$ 也因 $g'$ 有界而保该空间。固定方向上的差商依然由 $M|h|$ 控制并收敛到 $g'(s)h$，故 Fréchet 导数若存在，必为此乘子。由于 $g$ 不仿射，存在 $c\ne0$ 使 $R=g(s+c)-g(s)-g'(s)c\ne0$，否则这个固定的切线就会等于全实线上的 $g$。令 $h_n=c1_{\{n\}}$；其范数为 $|c|2^{-n/p}\to0$，而余项只在第 $n$ 个原子非零，范数为 $|R|2^{-n/p}$。比值恒为 $|R|/|c|>0$，原子质量完全约掉，故无 Fréchet 导数。

</div>
