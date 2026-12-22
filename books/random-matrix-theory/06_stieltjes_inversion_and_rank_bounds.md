# 第六章　只知道一条复变换曲线，怎样数回区间里的特征值

有两个恰好位于区间端点的特征值。若先把每个特征值抹成一个窄峰再对区间积分，这两个峰是全算、完全不算，还是各算一半？第五章借复变换分开了零点原子与近零的连续密度；本章把这个做法写成一般的反演公式，定量说明平滑读数与原谱之间的误差，并检验少量矩阵变化能把读数改动多少。

## 6.1 虚部是把每个谱点抹成一个窄峰

**定义 6.1（实轴测度的 Stieltjes 变换）。** 设 $\mu$ 是实轴上有限正测度。对 $z=x+i\eta$、$\eta>0$，沿用第三、五章的符号
$$
G_\mu(z)=\int_{\mathbb R}\frac{d\mu(t)}{z-t}.
$$
因为 $|z-t|\ge\eta$，积分绝对收敛，且 $|G_\mu(z)|\le\mu(\mathbb R)/\eta$。取虚部得到
$$
-\frac1\pi\operatorname{Im}G_\mu(x+i\eta)
=\int_{\mathbb R}P_\eta(x-t)\,d\mu(t),\qquad
P_\eta(s)=\frac{\eta}{\pi(s^2+\eta^2)} .
\tag{6.1}
$$
这是高为 $\eta$ 处对谱的读数。$P_\eta$ 积分为 $1$，可由 $s/\eta$ 的反正切原函数得到；半峰宽为 $\eta$。使用 $1/(t-z)$ 的书会得到相反的虚部符号，不能混用。对于实对称 $n$ 阶矩阵 $A$，记 $R_A(z)=(zI-A)^{-1}$；由谱分解及经验谱测度 $\mu_A$ 的定义，
$$
G_{\mu_A}(z)=n^{-1}\operatorname{tr}R_A(z),\qquad
\|R_A(z)\|_{\rm op}\le \eta^{-1}.
\tag{6.2}
$$

**定理 6.2（区间反演与原子）。** 对 $a<b$，
$$
-\lim_{\eta\downarrow0}\frac1\pi\int_a^b\operatorname{Im}G_\mu(x+i\eta)\,dx
=\mu((a,b))+\frac12\mu(\{a\})+\frac12\mu(\{b\}).
\tag{6.3}
$$
对单独的实点 $t_0$，
$$
-\lim_{\eta\downarrow0}\eta\,\operatorname{Im}G_\mu(t_0+i\eta)=\mu(\{t_0\}).
\tag{6.4}
$$

**证明。** 在式（6.1）交换 $x,t$ 的积分后，单个 $t$ 被计入的比例是
$$
\frac1\pi\left(\arctan\frac{b-t}{\eta}-\arctan\frac{a-t}{\eta}\right).
$$
该量在 $[0,1]$ 内。当 $t\in(a,b)$ 时它趋于一；当 $t\notin[a,b]$ 时趋零；当 $t$ 为任一端点时趋于 $1/2$。用有界收敛得到（6.3）。对（6.4），被积核为 $\eta^2/((t_0-t)^2+\eta^2)$，有界于一且点态收敛到 $t=t_0$ 的指标函数，再用有界收敛即可。因端点质量可另由（6.4）得出，区间公式确定全部测度。

**例题 6.3（高峰与原子不是一回事）。** 对均匀分布在 $[-1,1]$ 的概率测度，$(P_\eta*\mu)(0)=\arctan(1/\eta)/\pi\to1/2$；对单位点质量 $\delta_0$，$(P_\eta*\delta_0)(0)=1/(\pi\eta)$。前者的中央读数趋向通常的密度，后者的读数发散但发散率恰对应一份点质量。式（6.4）在前一种情况下给 $0$，在后一种情况下给 $1$。

## 6.2 固定一个虚部，能证明怎样的弱收敛

**命题 6.4（平滑误差与弱收敛判据）。** 记 $\omega_f(\delta)=\sup_{|s-t|\le\delta}|f(s)-f(t)|$ 为有界一致连续函数 $f$ 的连续模。对每个 $\delta,\eta>0$，
$$
\sup_{t\in\mathbb R}|(P_\eta*f)(t)-f(t)|
\le\omega_f(\delta)+\frac{4\|f\|_\infty\eta}{\pi\delta}.
\tag{6.5}
$$
若 $\mu_j,\mu$ 都是概率测度，且对每个 $z$（$\operatorname{Im}z>0$）有 $G_{\mu_j}(z)\to G_\mu(z)$，则 $\mu_j$ 弱收敛到 $\mu$；反过来也成立。

**证明。** 对平滑误差积分分开 $|s|\le\delta$ 与 $|s|>\delta$。第一部分由连续模控制；后一部分的差值至多 $2\|f\|_\infty$，核的尾部质量由 $2\eta\int_\delta^\infty s^{-2}ds/\pi=2\eta/(\pi\delta)$ 控制，给出（6.5）。先令 $\eta$ 小、再令 $\delta$ 小，即可使上界趋零；例如取 $\delta=\sqrt\eta$。

对紧支撑连续的 $f$，先取定 $\eta>0$。由式（6.1）和 $|G_{\mu_j}(x+i\eta)|\le1/\eta$，用支配收敛可让 $j\to\infty$：
$$
\int (P_\eta*f)\,d\mu_j
=-\frac1\pi\int f(x)\operatorname{Im}G_{\mu_j}(x+i\eta)\,dx
\ \longrightarrow\ \int(P_\eta*f)\,d\mu .
$$
因两边都是概率测度，式（6.5）对两者给同一平滑误差上界，使原函数的积分也收敛。接着取一扇紧支撑的连续窗 $\chi$，满足 $0\le\chi\le1$ 且 $\int\chi\,d\mu$ 任意接近 $1$（例如在足够大的有限区间上令它恒等于一）。则 $\int(1-\chi)\,d\mu_j$ 最终也小。对任一有界连续的 $f$，先把 $f\chi$ 的积分取极限，再用尾部质量控制 $f(1-\chi)$，即得到所需的弱收敛。反向则因为实部、虚部分别由实轴上的有界连续函数 $t\mapsto(z-t)^{-1}$ 给出。

这个证明先固定 $\eta$ 后让矩阵变大，最后才把谱窗变窄。它没有把固定 $\eta$ 的收敛自动提升为在依赖矩阵阶数的 $\eta$ 下同样精确。

## 6.3 只改变几个方向，变换会动多远

**命题 6.5（有限秩误差传到复读数）。** 若 $A,B$ 为同阶实对称 $n$ 阶矩阵，且 $\operatorname{rank}(B-A)\le r$，则对 $\eta>0$，
$$
|G_{\mu_A}(x+i\eta)-G_{\mu_B}(x+i\eta)|\le\frac{\pi r}{n\eta}.
\tag{6.6}
$$

**证明。** 记 $F_\mu(s)=\mu((-\infty,s])$。对 $g(t)=(z-t)^{-1}$ 有 $g'(s)=(z-s)^{-2}$，且 $g(t)=-\int_t^\infty g'(s)\,ds$。因为 $|g'|$ 在实轴上可积，Fubini 给
$$
G_\mu(z)=-\int_{\mathbb R}F_\mu(s)(z-s)^{-2}\,ds.
$$
由第三章命题 3.1，$\|F_{\mu_A}-F_{\mu_B}\|_\infty\le r/n$。又 $\int_{\mathbb R}|z-s|^{-2}\,ds=\pi/\eta$，所以得到（6.6）。这只保证一个被平滑读过的整体比例较稳，不约束单个指定特征值一定移动很小。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　取 $\mu=\frac14\delta_{-1}+\frac34\delta_2$。写出 $G_\mu(z)$；求式（6.3）对 $a=-1,b=2$ 的反演读数，再用式（6.4）核对 $-1$ 与 $2$ 的点质量。解释为什么反演读数不是开区间的质量。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　令 $\mu$ 为 $[-1,1]$ 上的均匀概率测度。把 $(P_\eta*\mu)(x)$ 写成两个反正切之差，并求 $|x|<1$、$|x|=1$、$|x|>1$ 三种极限。端点读数为正是否意味着端点有原子？

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　对概率测度 $\mu$ 及 $z=x+i\eta$，证明 $|G_\mu(z)|\le1/\eta$ 的等号成立当且仅当 $\mu=\delta_x$。再对实对称矩阵的算子范数界 $\|R_A(z)\|_{\rm op}\le1/\eta$ 写出不同的等号条件。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　考察 $\mu_j=\delta_j$。求其变换的逐点极限，证明这不是任何概率测度的变换，并用一个概率质量的检验证明 $\mu_j$ 没有概率测度的弱极限。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　对命题 6.5 的 $A,B$，设实值函数 $h$ 连续且在有限个区间上分段 $C^1$，$\lim_{t\to+\infty}h(t)=0$、$\int_{\mathbb R}|h'|<\infty$。证明两份经验谱对 $h$ 的积分差绝对值至多为 $(r/n)\int|h'|$。应用于由两个线性边坡夹着高度 $1$ 的平台窗，说明不论平台与边坡有多窄，这个上界如何变化。

</div>
