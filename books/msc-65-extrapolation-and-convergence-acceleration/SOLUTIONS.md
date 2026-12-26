# 习题解答

## 第一章　误差展开与 Richardson 外推

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**1.1　解。** 细步长样本为 $F(h/3)=3+2h/3-h^2/3$。把粗、细两个样本按权重 $-1/2,3/2$ 组合，得到
$$
\frac{3F(h/3)-F(h)}2=3+h^2 .
$$
两样本之差除以 $3-1$，给出 $\widehat e_{\mathrm f}(h)=2h/3-4h^2/3$。实际细步长误差是 $2h/3-h^2/3$，比估计大 $h^2$。估计保留了实际误差的一阶项。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**1.2　解。** 原点导数为 $3$。在 $f(h)-f(-h)$ 中偶次项抵消，除以 $2h$ 后得到 $D(h)=3-2h^2+h^4$。于是
$$
\frac{4D(h/2)-D(h)}3=3-\frac{h^4}{4}.
$$
在 $h=1/2$ 时，$D(1/2)=41/16$，$D(1/4)=737/256$，外推值为 $191/64$。各自减去 $3$，依次得到 $-7/16,-31/256,-1/64$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**1.3　解。** 细步长误差是 $h^2(\log h-\log2)/4$。代入权重后，含 $\log h$ 的部分抵消，得到
$$
\mathcal R_2(h;2)-L=-\frac{\log2}{3}h^2 .
$$
把绝对误差除以 $h^4$ 得 $(\log2)/(3h^2)$，当 $h\downarrow0$ 时无界。因此误差为二阶。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**1.4　解。** 令 $a=c(1-r^{-p})$。由 $c\neq0$ 和 $r>1$ 得 $a\neq0$。在 $r$ 固定时，两组差分别是
$$
F(h)-F(h/r)=ah^p+O(h^q),\qquad
F(h/r)-F(h/r^2)=ar^{-p}h^p+O(h^q).
$$
第二组差除以 $h^p$ 后趋于 $ar^{-p}\neq0$，故充分小的正步长使分母非零。同除以 $h^p$，差商趋于 $r^p>0$。绝对值及以 $r$ 为底的对数均在该极限处连续，结论随之成立。若 $F(h)=L+h^q$，则它满足 $c=0$ 的展开，而差商恒等于 $r^q$，阶数估计恒等于 $q$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**1.5　解。** 设 $g(h)=Ah^4+B\epsilon/h$。其导数
$$
g'(h)=\frac{4Ah^5-B\epsilon}{h^2}
$$
在 $h_*=(B\epsilon/(4A))^{1/5}$ 左侧为负、右侧为正。故在给定区间内唯一最小点为 $\min(h_0,h_*)$。给定数值使 $h_*=1/4\leq h_0$，两项分别为 $1/256,4/256$，总上界为 $5/256$。

</div>

## 第二章　外推表与 Romberg 求积

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**2.1　解。** 在零点计算 Lagrange 基多项式，得到
$$
w_0=\frac{(1/2)(1/4)}{(1-1/2)(1-1/4)}=\frac13,\qquad
w_1=\frac{1\cdot(1/4)}{(1/2-1)(1/2-1/4)}=-2,\qquad
w_2=\frac{1\cdot(1/2)}{(1/4-1)(1/4-1/2)}=\frac83 .
$$
所以放大系数为 $5$。权重保留常数且消去一次、二次项，余差只有三次项，等于 $1/3-2/8+(8/3)/64=1/8$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**2.2　解。** 三个原始值依次为 $4,77/32,4247/2048$。应用第一列递推得到 $R_{1,1}=15/8$、$R_{2,1}=1005/512$，继而
$$
R_{2,2}=\frac{16(1005/512)-15/8}{15}=\frac{63}{32}.
$$
一般地，令 $P(t)$ 是在三个互异节点 $t_0,t_1,t_2$ 上插值 $t^3$ 的次数至多为二的多项式。$t^3-P(t)$ 是首一三次多项式，三个节点都是其零点，所以它等于 $(t-t_0)(t-t_1)(t-t_2)$。令 $t=0$ 即得 $P(0)=t_0t_1t_2$。本题 $t_i=h_i^2$，故也可直接求得 $R_{2,2}=2-2(1)(1/4)(1/16)=63/32$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**2.3　解。** 记端点为 $a,b$，中点为 $m$。粗公式是 $Q_h=h[f(a)+f(b)]/2$，细公式是 $Q_{h/2}=h[f(a)+2f(m)+f(b)]/4$。所以组合为
$$
\frac h6 f(a)+\frac{2h}{3}f(m)+\frac h6 f(b).
$$
对 $x^3$ 在 $[0,1]$ 上的积分，公式给出 $0+(2/3)(1/8)+1/6=1/4$。当 $f$ 的次数至多为三时，单元中点展开精确，只有 $f''(m)$ 产生梯形误差。因为 $f'$ 的次数至多为二，精确有 $f'(b)-f'(a)=hf''(m)$，故粗网格误差等于 $h^2[f'(b)-f'(a)]/12$。细网格各单元的端点导数差相加同样得到 $f'(b)-f'(a)$，误差正好是粗网格的四分之一，因此组合后误差为零。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**2.4　解。** 在较小节点 $t$ 的权重是 $(1+\eta)/\eta$，在较大节点的权重是 $-1/\eta$。绝对值之和为 $1+2/\eta$。要求 $1+2/\eta\leq10$，等价于 $\eta\geq2/9$。在等号处，较小节点加入 $+\varepsilon$，较大节点加入 $-\varepsilon$，则两项同向叠加，外推值恰增加 $10\varepsilon$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**2.5　解。** 尖点 $1/5$ 从未落在二分网格的节点上。其余单元上函数线性，梯形公式精确。尖点单元的长度记为 $h=h_j$，两侧长度是 $\theta_jh,(1-\theta_j)h$。两块三角形给出的精确积分为
$$
\frac{h^2}{2}\bigl(\theta_j^2+(1-\theta_j)^2\bigr),
$$
而端点梯形给出的面积为 $h^2/2$，相减为 $h^2\theta_j(1-\theta_j)$。由于 $2^j\bmod5$ 依次循环 $1,2,4,3$，令 $c_j=\theta_j(1-\theta_j)$，则偶数 $j$ 时 $c_j=4/25$，奇数 $j$ 时 $c_j=6/25$。记真积分为 $I$，用 $h_{j-1}=2h_j$，得到
$$
R_{j,1}-I=\frac{4h_j^2(c_j-c_{j-1})}{3}
=\frac{8}{75}(-1)^{j+1}h_j^2\qquad (j\geq1).
$$
有符号误差在相邻层交替，绝对误差恰为 $(8/75)h_j^2$，所以仍为二阶。

</div>

## 第三章　Aitken 变换与退化

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**3.1　解。** 前三项是 $5,2,7/2$，相邻差为 $-3,3/2$，比值为 $-1/2$。负比率使相邻差异号，在计算二阶差时得到 $c_0=3/2-(-3)=9/2$。因此 $A_0=5-9/(9/2)=3$，恰等于极限。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**3.2　解。** 极限为 $0$，前三项是 $1,5/9,17/81$，从而 $d_0=-4/9,c_0=8/81$。所以 $A_0=1-(16/81)/(8/81)=-1$。其绝对误差与第一项的绝对误差同为 $1$，大于最新样本 $s_2$ 的绝对误差 $17/81$。一般地，
$$
c_n=\frac89\,3^{-n}-\frac{64}{81}\,9^{-n}
\ \geq\ \frac{8}{81}\,3^{-n}>0
$$
保证每个窗口都可用。又 $s_n=3^{-n}(2-3^{-n})>0$，所以 $s_{n+1}/s_n\to1/3$。这个比率属于 $(-1,1)$，应用定理 3.3 得 $A_n/s_n\to0$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**3.3　解。** 写 $k=n+1$，则原误差比率为 $(k/(k+1))^2$，其极限为 $1$。通分得到
$$
d_n=-\frac{2k+1}{k^2(k+1)^2},\qquad
c_n=\frac{6k^2+12k+4}{k^2(k+1)^2(k+2)^2}>0 .
$$
所以 $k^3d_n\to-2$ 且 $k^4c_n\to6$。除以原误差 $1/k^2$，Aitken 公式给出
$$
\frac{A_n-L}{s_n-L}=1-\frac{(k^3d_n)^2}{k^4c_n}\ \longrightarrow\ 1-\frac46=\frac13 .
$$

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**3.4　解。** 有 $\widehat d=-1/2,\widehat c=1/4$，所以 $\widehat A=0$。因为 $1/4>4/100$，所有满足给定误差界的真实分母均非零。将数值代入 (3.1)，上界为
$$
\frac1{100}
+\frac{4(1/100)(1/2+1/100)}{1/4}
+\frac{4(1/100)(1/2+2/100)^2}{(1/4)(1/4-4/100)}
=\frac{25}{84}.
$$
缩小后的观测是 $(1/100,1/200,1/400)$。真实三元组可取 $(0,0,0)$，三个坐标都在对应的观测区间内。此时真实二阶差为零，按三点变换的定义该窗口未定义。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**3.5　解。** 原窗口的一阶差、二阶差分别记作 $d_n,c_n$，新窗口中它们成为 $\alpha d_n,\alpha c_n$。因为 $\alpha\neq0$，新旧分母同时为零或同时非零。在非零情形，
$$
t_n-\frac{(\alpha d_n)^2}{\alpha c_n}
=\alpha\left(s_n-\frac{d_n^2}{c_n}\right)+\beta
=\alpha A_n+\beta .
$$
构造序列时，令 $u_m=1/(m+2)$，对每个 $m\geq0$ 依次放入三项 $u_m,u_m+u_m^2,u_m+2u_m^2$。它们严格为正，且每组最大值 $u_m+2u_m^2\to0$，故整个序列趋零。对所有 $n=3m$，两相邻差均为 $u_m^2>0$，二阶差恰好为零。

</div>

## 第四章　正项尾和与交错差分

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**4.1　解。** 交错和为 $\int_0^1t/(1+t)\,\mathrm{d}t=1-\log2$。由积分或直接差分，$D_{0,0}=1/2$、$D_{0,1}=1/6$、$D_{0,2}=1/12$，因此 $E_{0,2}=1/4+1/24=7/24$。由于 $m=0$，留下的是正余项，大小在 $1/96$ 和 $1/48$ 之间。故交错和位于 $[7/24+1/96,\,7/24+1/48]=[29/96,5/16]$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**4.2　解。** 展开被积式有
$$
a_n=\frac1{n+1}-\frac2{n+2}+\frac1{n+3}
=\frac2{(n+1)(n+2)(n+3)}.
$$
由 (4.1) 约去一个 $1-t$，从第 $m$ 项起的尾和为 $\int_0^1 t^m(1-t)\,\mathrm{d}t=1/((m+1)(m+2))$。它减去从第 $m+1$ 项起的尾和所得分数是 $2/((m+1)(m+2)(m+3))$，恰等于 $a_m$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**4.3　解。** $a_3=1/4,a_4=1/5,a_5=1/6$，所以
$$
D_{3,0}=1/4,\quad D_{3,1}=1/4-1/5=1/20,\quad
D_{3,2}=1/4-2/5+1/6=1/60.
$$
带上因子 $(-1)^3$，变换值是 $E_{3,2}=-(1/8+1/80)=-11/80$。正量 $E_{3,2}-S_3$ 介于 $1/480$ 与 $1/240$，故
$$
-\frac{17}{120}=-\frac{11}{80}-\frac1{240}
\le S_3\le -\frac{11}{80}-\frac1{480}=-\frac{67}{480}.
$$

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**4.4　解。** 展开差分可得
$$
E_{0,3}=\frac12a_0+\frac14(a_0-a_1)+\frac18(a_0-2a_1+a_2)
=\frac78a_0-\frac12a_1+\frac18a_2.
$$
权重绝对值之和为 $3/2$，所以观测扰动至多为 $3/2000$。分别给三个样本加入 $1/1000,-1/1000,1/1000$，所有项都使 $E_{0,3}$ 增加，增量恰等于这个上界。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**4.5　解。** 由 (4.1)，$m=0$ 的尾和就是 $\int_0^1(1-t)^{\alpha-1}\,\mathrm{d}t$。若 $\alpha=0$，它为发散的对数型积分。若 $\alpha>0$，令 $s=1-t$，得到 $\int_0^1s^{\alpha-1}\,\mathrm{d}s=1/\alpha$。对每个 $\alpha\ge0$，$w$ 都连续非负，因而根据定理 4.2 的证明，交错和总存在，等于 $\int_0^1(1-t)^\alpha/(1+t)\,\mathrm{d}t$。

</div>

## 第五章　Euler–Maclaurin 认证

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**5.1　解。** 逐项求原函数并让平均为零，得到
$$
B_3(t)=t^3-\frac32t^2+\frac12t,\qquad
B_4(t)=t^4-2t^3+t^2-\frac1{30}.
$$
令 $s=t(1-t)$，则 $0\le s\le1/4$ 且 $B_4=s^2-1/30$。它的最小值在两端，为 $-1/30$，最大值在中点，为 $1/16-1/30=7/240<1/30$。故最大绝对值是 $1/30$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**5.2　解。** 此时积分为 $4^4/4=64$。第一导数的端点差是 $48$，系数为 $1/12$，修正为 $4$。第三导数恒为六，所以第二个修正为零。第四导数恒为零，故 (5.1) 的积分余项为零。于是 $T_{0,4}=68$。将两端漏计的另一半补回，得 $\sum_{n=0}^4n^3=68+32=100$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**5.3　解。** 当 $f(x)=x^{-3}$，$f'=-3x^{-4}$、$f'''=-60x^{-6}$、$f^{(4)}=360x^{-7}$。所以 (5.2) 在 $p=2$ 时给出的近似是
$$
\frac1{2M^2}+\frac1{2M^3}+\frac1{4M^4}-\frac1{12M^6}.
$$
积分余项的绝对值至多 $(1/720)\int_M^\infty 360x^{-7}\,\mathrm{d}x=1/(12M^6)$。取 $M=2$，近似为 $155/768$，余项半径为 $1/768$，于是尾和位于 $[77/384,13/64]$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**5.4　解。** 几何级数给 $\sum_{n=1}^\infty 2^{-n}=1$。写成 $f(x)=e^{-\lambda x}$ 后，$\int_1^\infty f(x)\,\mathrm{d}x=1/(2\lambda)$，$f(1)/2=1/4$，$-f'(1)/12=\lambda/24$，所以 $p=1$ 的近似是 $1/(2\lambda)+1/4+\lambda/24$。而 $\max|B_2|=1/6$，且 $\int_1^\infty|f''(x)|\,\mathrm{d}x=\lambda/2$，所以有
$$
\left|1-\left(\frac1{2\lambda}+\frac14+\frac{\lambda}{24}\right)\right|
\le\frac{\lambda}{24}.
$$

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**5.5　解。** 根据 (5.3) 的充分条件，需 $21M^7\ge50000$。比较 $21\cdot3^7=45927$ 与 $21\cdot4^7=344064$，且 $M^7$ 严格递增，最小可用整数为 $4$。先加前三项得到 $1+1/4+1/9=49/36$。余下从第四项起的尾和位于
$$
\left[\frac{8719}{30720},\ \frac{8719}{30720}+\frac1{344064}\right],
$$
其中左端是 $L_4$。将此前的 $49/36$ 加到区间两端，就得到原无穷和的包围。

</div>
