# 第一百三十九章 奇维有限域球面的 Salié 显式谱与距离混合

前章将球面变换归结为一维指数和。偶维的一般非零半径频带涉及 Kloosterman 和，奇维则多一个二次乘法字符。本章通过有限 Fourier 反演直接计算后者（Salié 和），不用外部深层指数和定理。由此可得到奇维球面邻接谱的平方根级控制、距离实现阈值与异常中心的计数。

## 139.1 Salié 和的基本定义与零参数

保持前章的奇素数 $p$、非平凡加性字符 $\chi$、二次字符 $\eta$ 与 Gauss 和 $G$。对 $a,b\in\mathbb F_p$ 定义

$$
\mathcal S(a,b)=\sum_{s\ne0}\eta(s)\chi(as+b/s).
$$

若 $b=0$，由 Gauss 和的基本变换，$\mathcal S(a,0)=\eta(a)G$ 对所有 $a$ 成立（$a=0$ 时两边均为0）。以 $s^{-1}$ 作变量；因为 $\eta(s^{-1})=\eta(s)$，有 $\mathcal S(a,b)=\mathcal S(b,a)$，所以 $a=0$ 也立即得到对应公式。真正非退化情形是否仍有 $\sqrt p$ 级界，需处理 $as+b/s$ 的相位抵消。

## 139.2 用一维 Fourier 反演证明含相位显式式

固定 $b\ne0$。本章证明

$$
\boxed{\mathcal S(a,b)=G\eta(b)\sum_{v^2=4ab}\chi(v).}
$$

右边允许无根时为空和、零根时只计一个根。证明方法是把两边看作关于 $a$ 的函数，使用非归一化负号 Fourier 变换。取 $u\in\mathbb F_p$，左边的变换为

$$
\begin{aligned}
\sum_a\mathcal S(a,b)\chi(-au)
&=\sum_{s\ne0}\eta(s)\chi(b/s)\sum_a\chi(a(s-u))\\
&=\begin{cases}
p\eta(u)\chi(b/u),&u\ne0,\\
0,&u=0.
\end{cases}
\end{aligned}
$$

右边的变换中对每个 $v$ 唯一对应 $a=v^2/(4b)$，因此变成

$$
G\eta(b)\sum_v\chi(v-uv^2/(4b)).
$$

若 $u=0$，内和为0。若 $u\ne0$，用第138章的配方公式取二次系数 $-u/(4b)$、一次系数1，得内和

$$
\eta(-u/(4b))G\chi(b/u).
$$

于是总系数 $G^2\eta(b)\eta(-u/(4b))$，由 $\eta(4)=1$、$\eta(b)^2=1$ 和 $G^2=\eta(-1)p$ 化为 $p\eta(u)$。两边全部 Fourier 系数相同，由有限维 Fourier 反演得到显式式。

当 $a,b\ne0$，若 $ab$ 非平方，和为0；若为平方，根成两点 $v,-v$（$v\ne0$），其相位和为 $\chi(v)+\chi(-v)=2\operatorname{Re}\chi(v)$。结合零参数情形得到所有参数的界

$$
\boxed{|\mathcal S(a,b)|\le2\sqrt p.}
$$

在恰一个参数为零时，模为 $\sqrt p$；两个参数皆零时为0。这里整数因子2直接来自至多两个平方根，而非依赖一般有理指数和的 Weil 界。

## 139.3 奇维球面的精确非零频率式

现在令 $d=2m+1$、$m\ge1$，$Q(x)=\sum_j x_j^2$、$F_r(\xi)$ 为前章未归一化球面 Fourier 变换。令 $\epsilon=\eta(-1)^{m+1}$，则 $G^{d+1}/p=\epsilon p^m$。对任意 $\xi\ne0$，第138章得

$$
F_r(\xi)=\frac{G^d}{p}\mathcal S\bigl(-r,-Q(\xi)/4\bigr).
$$

若 $Q(\xi)=0$（允许非零各向同性向量），用第1节得

$$
F_r(\xi)=\epsilon p^m\eta(-r).
$$

若 $Q(\xi)\ne0$，用显式式，两个原参数之积的四倍为 $rQ(\xi)$，故

$$
\boxed{
F_r(\xi)=\epsilon p^m\eta(-Q(\xi))
\sum_{v^2=rQ(\xi)}\chi(v)\qquad(Q(\xi)\ne0,\ \xi\ne0).
}
$$

于是当 $r\ne0$ 且 $Q(\xi)\ne0$、$rQ(\xi)$ 非平方时，本征值准确为零；若乘积为非零平方，则本征值为 $\epsilon p^m\eta(-Q(\xi))$ 乘两个互为共轭的单位相位。而 $r=0$ 时平方根唯一为零，得到 $F_0(\xi)=\epsilon p^m\eta(-Q(\xi))$ 对 $Q(\xi)\ne0$，$F_0(\xi)=0$ 对非零且 $Q(\xi)=0$。因此

$$
\boxed{\lambda_r=\max_{\xi\ne0}|F_r(\xi)|\le2p^m\ (r\ne0),
\qquad\lambda_0=p^m.}
$$

零球面等号可用 $\xi=(1,0,\ldots,0)$ 验证，而非零球面只给统一上界，不声称最大绝对值必等于两倍。

## 139.4 距离计数、全部距离出现及谱混合

球面大小在奇维为 $k_r=p^{2m}+\epsilon p^m\eta(-r)$；对于零半径，此式也适用因为 $\eta(0)=0$。因 $p^m>1$，$k_r>0$。结合前章距离混合估计，令 $N=p^d$、$\alpha_E=|E|/N,\alpha_H=|H|/N$，对非零 $r$ 有

$$
\left|n(E,H;r)-\frac{k_r|E||H|}{N}\right|
\le 2p^m\sqrt{|E||H|(1-\alpha_E)(1-\alpha_H)}.
$$

特别如果

$$
\boxed{\sqrt{|E||H|}>\frac{2p^{m+1}}{1-p^{-m}},}
$$

则 $k_r\ge p^{2m}(1-p^{-m})$ 保证前章的距离实现充分条件对每个非零 $r$ 均成立。因此两个点集之间实现全部非零距离值。对于同一集合 $E=H$，条件化为 $|E|>2p^{m+1}/(1-p^{-m})$。这个阈值的表述只给充分条件，不断言其为极值最优量级，也不保证小集合未达到阈值就不能实现全部距离。

归一化转移 $P_r=A_r/k_r$ 在去常数子空间的算子范数满足

$$
\frac{\lambda_r}{k_r}\le\frac{2}{p^m-1}\quad(r\ne0),\qquad
\frac{\lambda_0}{k_0}=p^{-m}.
$$

故当 $p^m>3$ 时非零半径图的随机游走按照此上界几何混合。对于 $p^m=3$ 的边界参数，这个粗上界为1；单靠它并不能推出严格混合速率。对零球面，包含自环的随机游走余谱模恰为 $p^{-m}$。如果去自环，则度数为 $p^{2m}-1$，余谱模上界为 $(p^m+1)/(p^{2m}-1)=1/(p^m-1)<1$，故仍得严格几何混合。

## 139.5 异常中心数的二次平均控制

对一个非空点集 $E\subset V$，令

$$
D_r(x)=\#\{y\in E:Q(y-x)=r\}=A_r1_E(x).
$$

其在全部中心上的均值为 $\mu_r=k_r|E|/N$。前章 Fourier 谱分解给去常数函数的平方估计

$$
\boxed{\sum_{x\in V}|D_r(x)-\mu_r|^2
\le\lambda_r^2 |E|(1-|E|/N).}
$$

因此对 $\delta>0$，由平方和上的 Markov 不等式，

$$
\#\{x:|D_r(x)-\mu_r|\ge\delta\}
\le\frac{\lambda_r^2|E|(1-|E|/N)}{\delta^2}.
$$

特别若中心完全缺少某个固定距离值 $r$ 的邻点，就有 $|D_r(x)-\mu_r|=\mu_r>0$。故

$$
\#\{x:D_r(x)=0\}\le
\frac{\lambda_r^2 N^2}{k_r^2 |E|}(1-|E|/N).
$$

代入非零距离的显式上界，得到 $\le4p^{2m+2}(1-|E|/N)/[(1-p^{-m})^2|E|]$。除以总中心数 $p^{2m+1}$，即缺少某个指定非零距离的中心比例至多

$$
\frac{4p(1-|E|/N)}{(1-p^{-m})^2|E|}.
$$

在 $|E|/p\to\infty$ 的素数趋大日程中，这个比例趋零。若要同一中心同时拥有全部非零距离，可再对 $p-1$ 个 $r$ 作并集界；这一具体方法需要更强的规模 $|E|/p^2\to\infty$ 才保证坏中心比例趋零。应区分“各距离均有某个点对实现”“对每一指定距离大多数中心实现”和“同一个中心实现全部距离”这三个不同结论。

## 习题

<div data-mb-exercise="ch139-ex01">

证明 Salié 和的零参数公式、交换对称性，以及关于 $a$ 的 Fourier 变换。

</div>

<div data-mb-exercise="ch139-ex02">

对 $b\ne0$ 用有限 Fourier 反演证明平方根相位显式公式，并给出所有参数下的模界。

</div>

<div data-mb-exercise="ch139-ex03">

计算奇维球面的非零频率谱，分别处理零半径和非零半径，并验证零球面谱模上界的等号。

</div>

<div data-mb-exercise="ch139-ex04">

推导全部非零距离实现的充分条件、非零半径混合速率，以及零半径图去自环后的混合速率。

</div>

<div data-mb-exercise="ch139-ex05">

证明各中心邻点数的平方平均控制，导出缺少一个指定非零距离和缺少任意非零距离的中心比例估计，比较二者的规模要求。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十九章)
