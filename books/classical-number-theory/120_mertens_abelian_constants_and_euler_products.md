# 第一百二十章　素数和的两种截断方式：Mertens 常数、Abel 常数与局部 Euler 乘积

我们已经用两种不同的方式测量同一等差类的素数：一是固定指数一，逐步扩大素数的截断位置；二是让指数从右侧趋于一，所有素数同时参与加权。这两个方法给出了相同的对数增长系数，但留下的常数并不相等。计算它们之间的差之后，还能直接确定只在一个等差类上取的有限 Euler 乘积的主项常数。

## 120.1 从硬截断到指数平滑

固定 $q\ge2$、$\gcd(a,q)=1$，仍记 $h=\varphi(q)$、$c=1/h$。记 $P_{q,a}(s)=\sum_{p\equiv a\ (q)}p^{-s}$，沿用 (116.5) 的常数 $C_{q,a}$：
$$
 P_{q,a}(1+\eta)=c\log(1/\eta)+C_{q,a}+o(1)
 \qquad(\eta\downarrow0).
$$
记 $M=M_{q,a}$ 为 (119.4) 中硬截断的常数。对每个 $\eta>0$，$p^{-\eta}=\eta\int_p^\infty u^{-1-\eta}\,\mathrm du$，由各项非负可交换求和积分（或先取有限素数和，再令截断增大），得到
$$
 \begin{aligned}
 P_{q,a}(1+\eta)
 &=\eta\int_1^\infty P_{q,a}^{\le}(u) u^{-1-\eta}\,\mathrm du\\
 &=\int_0^\infty e^{-v}P_{q,a}^{\le}(e^{v/\eta})\,\mathrm dv ,
 \end{aligned}
 \tag{120.1}
$$
其中换元 $v=\eta\log u$。对 $y>0$ 写 $P_{q,a}^{\le}(e^y)=c\log y+M+r(y)$。由 (119.4)，$r(y)\to0$ 当 $y\to\infty$；在 $0<y<\log2$ 时没有素数，故 $r(y)=-c\log y-M$，于零处局部可积。其余有限区间内它亦有界。因而对任意固定 $Y\ge1$，
$$
 \int_0^{\eta Y}e^{-v}|r(v/\eta)|\,\mathrm dv
 \le\eta\int_0^Y|r(y)|\,\mathrm dy\longrightarrow0.
$$
在 $v\ge\eta Y$ 上，剩余积分模长不超过 $\sup_{y\ge Y}|r(y)|$，该界随 $Y\to\infty$ 趋于零。因此 $\int_0^\infty e^{-v}r(v/\eta)\,\mathrm dv=o(1)$。代入 (120.1)，得
$$
 C_{q,a}=M_{q,a}+c\int_0^\infty e^{-v}\log v\,\mathrm dv .
 \tag{120.2}
$$
积分于零附近由 $|\log v|$ 的可积性控制，于无穷远因指数衰减绝对收敛。

## 120.2 平滑产生的常数恰是负的 Euler 常数

写 $\gamma=\lim_{n\to\infty}(H_n-\log n)$，其中 $H_n=\sum_{k=1}^n1/k$。用一个有限积分逼近可直接证明
$$
 \int_0^\infty e^{-v}\log v\,\mathrm dv=-\gamma.
 \tag{120.3}
$$
事实上对正整数 $N$，定义
$$
 I_N=\int_0^N(1-v/N)^N\log v\,\mathrm dv.
$$
将被积函数在 $v>N$ 处设为零，则其模长被 $e^{-v}|\log v|$ 控制（由 $1-u\le e^{-u}$），且对每个固定正 $v$，$(1-v/N)^N\to e^{-v}$，所以 $I_N$ 由控制收敛趋于 (120.3) 左侧。换元 $v=Nu$，给出
$$
 I_N=N\left(\frac{\log N}{N+1}+\int_0^1(1-u)^N\log u\,\mathrm du\right).
$$
第二个积分用分部积分，$(1-u)^N$ 取从零起算的原函数 $[1-(1-u)^{N+1}]/(N+1)$，其与 $\log u$ 的乘积在两端都趋于零（零处为 $O(u\log u)$）。所以
$$
 \begin{aligned}
 \int_0^1(1-u)^N\log u\,\mathrm du
 &=-\frac1{N+1}\int_0^1\frac{1-(1-u)^{N+1}}u\,\mathrm du\\
 &=-\frac1{N+1}\sum_{j=0}^N\int_0^1(1-u)^j\,\mathrm du
 =-\frac{H_{N+1}}{N+1}.
 \end{aligned}
$$
因此 $I_N=\frac N{N+1}(\log N-H_{N+1})\to-\gamma$，即得 (120.3)。

**定理 120.1（两个素数和常数的关系）。**
$$
 \boxed{M_{q,a}=C_{q,a}+\frac{\gamma}{\varphi(q)}.}
 \tag{120.4}
$$
**证明。** 把 (120.3) 代回 (120.2)，整理得到所述等式，证毕。

例如模四两个单位类的硬截断常数与各自的 Abel 常数均差 $\gamma/2$，故对两个类的常数作差时两种截断方式给出相同的结果。

## 120.3 只在指定素数类上取有限乘积

对 $x\ge2$，定义正实数
$$
 Q_{q,a}(x)=\prod_{\substack{p\le x\\p\equiv a\ (q)}}(1-1/p),\qquad
 T_{q,a}=\sum_{\substack{p\equiv a\ (q)\\k\ge2}}\frac1{kp^k}.
$$
由于 $\sum_{n\ge2}1/[n(n-1)]=1$，第二个双和绝对收敛且非负，其对 $p>x$ 的尾和不超过 $\sum_{n>x}1/[n(n-1)]=O(1/x)$。记
$$
 G_{q,a}=\exp(-M_{q,a}-T_{q,a})>0.
$$

**命题 120.2（固定等差类的 Mertens 乘积）。** 有
$$
 Q_{q,a}(x)=G_{q,a}(\log x)^{-c}
        \left(1+o(1/\log x)\right).
 \tag{120.5}
$$

**证明。** 每个素数因子为正，故取实对数展开：
$$
 -\log Q_{q,a}(x)
 =\sum_{\substack{p\le x\\p\equiv a\ (q)}}\frac1p+
    \sum_{\substack{p\le x,\ p\equiv a\ (q)\\k\ge2}}\frac1{kp^k}
 = c\log\log x+M_{q,a}+T_{q,a}+o(1/\log x).
$$
第二个等号使用 (119.4) 和上述 $O(1/x)$ 尾界。两边再取负指数，余项为 $1+o(1/\log x)$，因为当实 $u\to0$ 时 $e^u=1+O(|u|)$，即得 (120.5)。证毕。

这里 $T_{q,a}$ 的筛选条件在 $p$ 而不在 $p^k$；它不同于第 119.2 节的 $J_{q,a}$，权重也不同。合并所有 $h$ 个单位类则会有一个简洁的常数公式。由主特征在一处的留数及 (116.2)，
$$
 \sum_{a\in U(q)}C_{q,a}
 =\log(h/q)-\sum_{p\nmid q}\sum_{k\ge2}\frac1{kp^k}.
$$
的确，将全部 $P_{q,a}(s)$ 相加，恰为主特征的素数和；主特征的 Euler 对数减去它就是高次项。再用 (120.4)（其中 $hc=1$）和 $\sum_a T_{q,a}=\sum_{p\nmid q}\sum_{k\ge2}1/(kp^k)$，得到
$$
 \prod_{a\in U(q)}G_{q,a}=\frac qh e^{-\gamma}.
 \tag{120.6}
$$
对模二，只余一个单位类，因此 $G_{2,1}=2e^{-\gamma}$；乘回素数二对应的因子 $1-1/2$ 后，得到普通 Mertens 乘积的主项 $e^{-\gamma}/\log x$。

## 习题

<div data-mb-exercise="ch120-ex01">

利用 (120.3) 的有限积分计算证明 $\int_0^\infty e^{-v}\log(v/b)\,\mathrm dv=-\gamma-\log b$ 对任意 $b>0$ 成立，并通过换元求 $\int_0^\infty e^{-bu}\log u\,\mathrm du$。

</div>

<div data-mb-exercise="ch120-ex02">

从 (120.4) 和 (116.1)–(116.2) 出发，利用模四非主特征的确切 $L(1,\chi)=\pi/4$，写出 $M_{4,1}-M_{4,3}$ 的绝对收敛高次项表示。并解释其中的 $\gamma$ 为什么消失。

</div>

<div data-mb-exercise="ch120-ex03">

证明对任意固定 $\lambda>0$，
$$
 \lim_{x\to\infty}
  \frac{Q_{q,a}(x^\lambda)}{Q_{q,a}(x)}
 =\lambda^{-1/\varphi(q)}.
$$
当 $\lambda>1$ 时将比值写成一个只含 $x<p\le x^\lambda$ 的有限乘积，并核对极限严格小于一。

</div>

<div data-mb-exercise="ch120-ex04">

模六只有单位类一和五。从 (120.6) 求 $G_{6,1}G_{6,5}$。将这两类的乘积再乘以素数二和三对应的因子，说明普通 Mertens 常数如何恢复。

</div>

<div data-mb-exercise="ch120-ex05">

证明
$$
 0\le T_{q,a}-\sum_{\substack{p\le x,\ p\equiv a\ (q)\\k\ge2}}\frac1{kp^k}\le1/\lfloor x\rfloor\quad(x\ge2).
$$
再解释为什么仅把 Euler 对数中二次及以上的项完全扔掉，虽然仍可得到正确的 $(\log x)^{-c}$ 量级，却不能得到正确的有限乘积的主项常数。

</div>
