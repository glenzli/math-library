# 第一百二十三章　双端协方差在小正则参数下的对数体积：秩斜率、常数项与临界修正

上一章给出了任意固定 $s>0$ 时可分离样本协方差的对数变换 $\mathcal I(s)=\int\log(1+x/s)d\nu(x)$ 的耦合标量闭式。本章将正则参数趋于零，精确计算该量的主对数增长及常数项。一般总体谱情况下，主系数只取决于有效秩；若两侧总体谱都与零隔开，还能求出常数与临界比例一的平方根修正。这说明整体谱的近零结构会以怎样的方式反映到对数行列式及体积估计上。

## 123.1　主对数斜率由正谱质量确定

仍设 $H_A,H_B$ 为非负紧支撑总体谱，记 $r_A=1-H_A(\{0\}),r_B=1-H_B(\{0\})$。整体样本谱为 $\nu$，其零质量已由定理 121.4 算出。

**命题 123.1（主对数斜率即有效秩比例）。** 无需对总体谱施加正下界，只要满足前述有界总体条件，就有
$$
\lim_{s\downarrow0}\frac{\mathcal I(s)}{\log(1/s)}
=1-\nu(\{0\})=\min(r_A,r_B/\gamma).
\tag{123.1}
$$

**证明。** 对 $x>0$，$\log(1+x/s)=\log(1/s)+\log(x+s)$，故该被积函数除以 $\log(1/s)$ 趋于一；对 $x=0$ 则始终为零。由前章的紧支撑整体谱结论，取 $L$ 使 $\nu$ 支撑于 $[0,L]$。当 $0<s<1/2$，
$$
0\le\frac{\log(1+x/s)}{\log(1/s)}
\le1+\frac{\log(1+L)}{\log 2}
$$
对所有谱点一致成立。由支配收敛得正谱质量，代入 (121.5) 即得到有效秩比例表达式。证毕。

这个主增长系数无法区分两个都具有相同有效秩的总体谱。为了识别它们造成的不同对数体积，需计算主对数项之外的常数。

## 123.2　两侧正下界总体的三种耦合边界

以下进一步设 $H_A,H_B$ 分别支撑于不含零的紧区间。记其对数矩和第一逆矩为
$$
L_A=\int\log a\,dH_A(a),\qquad L_B=\int\log b\,dH_B(b),
\quad
A_{-1}=\int a^{-1}dH_A(a),\quad B_{-1}=\int b^{-1}dH_B(b).
$$
这些量均有限且两个逆矩均严格正。令 $(d_s,c_s)$ 为 (122.3) 的正耦合解，设 $e_s=c_s/s>0$。利用上一章的零原子推导中两个量的关系，
$$
u_s=\int\frac1{1+a e_s}dH_A(a),\qquad
\widetilde u_s=\int\frac1{1+b d_s}dH_B(b),\qquad
c_s d_s=\gamma(1-u_s)=1-\widetilde u_s .
\tag{123.2}
$$
在正下界情况下 $r_A=r_B=1$，所以 $u_s\to(1-1/\gamma)_+$、$\widetilde u_s\to(1-\gamma)_+$。这提供三种不同的边界形态。

**引理 123.2（正总体下耦合解的边界）。**

- 若 $0<\gamma<1$，则 $d_s\to d_0\in(0,\infty)$，它是 $\int(1+b d_0)^{-1}dH_B=1-\gamma$ 的唯一正根，且 $c_s\to c_0=\gamma/d_0$。
- 若 $\gamma>1$，则 $e_s\to e_0\in(0,\infty)$，它是 $\int(1+a e_0)^{-1}dH_A=1-1/\gamma$ 的唯一正根，且 $s d_s\to D_0=1/e_0$。
- 若 $\gamma=1$，则 $d_s\to\infty,e_s\to\infty$，且 $s e_s d_s\to1$。

**证明。** 因两侧总体谱严格正，映射 $v\mapsto\int(1+a v)^{-1}dH_A$ 及样本侧相应映射对 $v\ge0$ 都连续，严格递减，从一趋于零。在 $\gamma<1$ 时，$\widetilde u_s\to1-\gamma\in(0,1)$，相应的严格单调反函数使 $d_s\to d_0$，再从 (123.2) 有 $c_s d_s\to\gamma$，得 $c_s\to\gamma/d_0$。在 $\gamma>1$ 时，$u_s\to1-1/\gamma\in(0,1)$，得 $e_s\to e_0$，且 $c_s d_s\to1$，所以由 $c_s=s e_s$ 得 $s d_s\to1/e_0$。临界 $\gamma=1$ 时两积分都趋零，严格单调反函数迫使两参数均趋于无穷，再由 (123.2) 得 $s e_s d_s\to1$。证毕。

## 123.3　次阶常数与非零谱对数矩

**定理 123.3（双侧正总体时对数行列式的精确常数）。** 在本节正下界条件下，定义 $k=\min(1,1/\gamma)$。当 $s\downarrow0$，
$$
\mathcal I(s)=k\log(1/s)+C_\gamma+o(1)
\tag{123.3}
$$
其中
$$
C_\gamma=
\begin{cases}
L_A+\log c_0+\gamma^{-1}\displaystyle\int\log(1+b d_0)dH_B-1,
&0<\gamma<1,\\[2mm]
L_A+L_B-1,&\gamma=1,\\[2mm]
\displaystyle\int\log(1+a e_0)dH_A+
\gamma^{-1}(L_B+\log D_0-1),&\gamma>1 ,
\end{cases}
\tag{123.4}
$$
参数均由引理 123.2 给出。此外
$$
C_\gamma=\int_{(0,\infty)}\log x\,d\nu(x)
\tag{123.5}
$$
为有限实数，未将零原子纳入对数矩。

**证明。** 由 (122.5)，
$$
\mathcal I(s)=\int\log(1+a e_s)dH_A(a)
+\gamma^{-1}\int\log(1+b d_s)dH_B(b)-\gamma^{-1}c_s d_s.
\tag{123.6}
$$
若 $\gamma<1$，$c_s\to c_0>0$、$d_s\to d_0>0$，把首项写为
$$
\log(1/s)+\int\log(s+a c_s)dH_A(a).
$$
由于 $a$ 远离零且 $c_s$ 收敛至正数，被积函数一致收敛于 $\log(a c_0)$。第二项连续地收敛至其 $d_0$ 值，最后一项由 $c_s d_s\to\gamma$ 趋于负一，给第一种常数。

若 $\gamma>1$，$e_s\to e_0$、$s d_s\to D_0>0$。首项直接收敛于相应 $e_0$ 值，第二项写成
$$
\gamma^{-1}\log(1/s)+\gamma^{-1}\int\log(s+b(s d_s))dH_B(b).
$$
因 $b$ 远离零且 $s d_s$ 有严格正极限，积分收敛至 $L_B+\log D_0$；最后一项趋于 $-1/\gamma$，得到第三种常数。

当 $\gamma=1$，$e_s,d_s\to\infty$，将两个对数积分分别改写为
$$
\log e_s+\int\log(a+1/e_s)dH_A(a),\qquad
\log d_s+\int\log(b+1/d_s)dH_B(b).
$$
由于两侧总体有正下界，两个额外积分分别趋于 $L_A,L_B$。而 $\log(e_s d_s)=\log(1/s)+\log(c_s d_s)$，由 $c_s d_s\to1$，后一对数趋零。再减去 $c_s d_s\to1$，即得临界常数。

证明 (123.5) 时，正谱总质量 $k$ 由定理 121.4 得到，故有精确恒等式
$$
\mathcal I(s)-k\log(1/s)=\int_{(0,\infty)}\log(x+s)d\nu(x).
$$
随着 $s\downarrow0$，被积函数递减趋向 $\log x$。极限谱紧支撑，所以对固定 $s\le1$，它们统一有有限上界；对上界减被积函数用单调收敛，可将右边极限识别为 $\int_{(0,\infty)}\log x\,d\nu(x)$（事先可能为负无穷）。刚才显式计算得到该极限是有限常数，故对数矩有限且等于 $C_\gamma$。证毕。

这一步只求出了整体极限测度的非零部分对数矩，并未宣称把每一张有限矩阵的非零根直接取对数后得到同样极限。后一断言还需要控制很小的正特征值，不能从固定 $s>0$ 的对数行列式收敛自动推出。

## 123.4　临界比例一的平方根修正

临界情况 $\gamma=1$ 同时出现两个发散的耦合参数，却留下一个有限对数常数。下面进一步计算常数之后的主修正。

**定理 123.4（临界对数变换的次阶项）。** 若 $\gamma=1$ 且两侧总体谱均与零隔开，则
$$
u_s=\int\frac{s}{s+x}d\nu(x)\sim \sqrt{A_{-1}B_{-1}\,s},
$$
且
$$
\mathcal I(s)=\log(1/s)+L_A+L_B-1+
2\sqrt{A_{-1}B_{-1}\,s}+o(\sqrt s).
\tag{123.7}
$$

**证明。** 由引理 123.2，$e_s,d_s\to\infty$。又因 $\gamma=1$，(123.2) 给 $u_s=\widetilde u_s$。由两侧正下界及支配收敛，
$$
e_su_s=\int\frac{e_s}{1+a e_s}dH_A(a)\to A_{-1},
\qquad
d_su_s=\int\frac{d_s}{1+b d_s}dH_B(b)\to B_{-1}.
$$
两式相乘，利用 $s e_s d_s\to1$，得 $u_s^2/s\to A_{-1}B_{-1}$，证明第一式。

令 $C(s)=\mathcal I(s)-\log(1/s)$。由定理 123.3 有 $C(s)\to L_A+L_B-1$，而 (122.4) 给 $C'(s)=u_s/s$。于是
$$
C'(s)\sim\sqrt{A_{-1}B_{-1}}\;s^{-1/2}.
$$
这个正函数在零附近可积。先在 $[\varepsilon,s]$ 上应用微积分基本定理，再令 $\varepsilon\downarrow0$ 得
$$
C(s)-(L_A+L_B-1)=\int_0^s\frac{u_t}{t}\,dt.
$$
将 $u_t/\sqrt t$ 的极限代入积分（对任意小误差，充分小 $t$ 时将其夹在主系数两侧），得到主项 $2\sqrt{A_{-1}B_{-1}}\sqrt s$ 与 $o(\sqrt s)$ 余项，即 (123.7)。证毕。

例如 $H_A=\delta_a,H_B=\delta_b$、$\gamma=1$，则 $C_1=\log(ab)-1$、修正项为 $2\sqrt{s/(ab)}$。这恰对应将参数一的 MP 谱统一放大 $ab$。当总体两侧包含不同正特征值，常数则依赖两端对数矩之和，而次阶平方根系数进一步依赖两端第一逆矩的乘积。这些不同总体统计量对应于不同的谱观察尺度。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十三章)

<div data-mb-exercise="ch123-ex01">

**习题 123.1。** 取 $H_A=\frac13\delta_0+\frac23\delta_1$、$H_B=\frac12\delta_0+\frac12\delta_2$、$\gamma=2$。求对数变换的主对数斜率，并说明为何不能直接把 (123.4) 的正下界常数式代入。

</div>

<div data-mb-exercise="ch123-ex02">

**习题 123.2。** 白总体 $H_A=H_B=\delta_1$，取 $0<\gamma<1$。求 $d_0,c_0$，使用 (123.4) 写出 MP 参数 $\gamma$ 的完整对数矩常数，并考察 $\gamma\uparrow1$ 的极限。

</div>

<div data-mb-exercise="ch123-ex03">

**习题 123.3。** 取 $H_A=\delta_a,H_B=\delta_b$（$a,b>0$）、$\gamma>1$。求 $e_0,D_0$ 及显式常数 $C_\gamma$，核对若同时把 $a$ 乘以 $t>0$，常数如何改变。

</div>

<div data-mb-exercise="ch123-ex04">

**习题 123.4。** 当 $\gamma=1,H_A=\frac12\delta_1+\frac12\delta_4,H_B=\delta_2$ 时，求 $L_A+L_B-1$、$A_{-1}B_{-1}$，并写出对数变换至平方根阶的展开。

</div>

<div data-mb-exercise="ch123-ex05">

**习题 123.5。** 令两侧正总体固定，并考察 $\gamma\downarrow0$。从 $d_0$ 的方程求 $d_0/\gamma\to1/b_1$（$b_1=\int b\,dH_B$），再证明 (123.4) 的欠参数化常数趋于 $L_A+\log b_1$。

</div>
