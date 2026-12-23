# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 在 $(0,1)$ 上，$v_\alpha$ 的导数为 $\alpha x^{\alpha-1}-1$。因为 $\alpha>0$，这个导数绝对可积，且对每个 $0\le x\le1$，
$$
\int_0^x(\alpha t^{\alpha-1}-1)\,dt=x^\alpha-x.
$$
特别地，积到 $1$ 的结果是零。

若 $v_\alpha\in V$，由定义 1.2 的积分表示和 §1.1 的不定积分求导事实，表示中的 $g$ 必须几乎处处等于 $\alpha x^{\alpha-1}-1$。反之，若这个导数平方可积，上面的积分表示就核对了定义 1.2 的全部条件。因为常数 $1$ 平方可积，$\alpha x^{\alpha-1}-1$ 平方可积当且仅当 $\alpha x^{\alpha-1}$ 平方可积。而
$$
\int_0^1\alpha^2 x^{2\alpha-2}\,dx<\infty
\quad\Longleftrightarrow\quad 2\alpha-2>-1.
$$
所以 $v_\alpha\in V$ 当且仅当 $\alpha>1/2$。临界值 $\alpha=1/2$ 对应的平方积分在 $0$ 处对数发散。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 每个 $v\in W$ 都满足 $v(0)=0$，但 $v(1)$ 不必为零。用 §1.1 的分部积分公式推导式（1.1），边界项成为
$$
[u'v]_0^1=u'(1)v(1)=\beta v(1).
$$
因此弱形式是求 $u\in W$，使得对每个 $v\in W$，
$$
\int_0^1u'v'=\int_0^1v+\beta v(1).
$$
对经典方程两次积分，并用两个给定条件，得到
$$
u(x)=(1+\beta)x-\frac{x^2}{2}.
$$
它从零起步，导数平方可积，所以属于 $W$；它满足 $-u''=1$ 和 $u'(1)=\beta$，代回分部积分等式就验证了弱形式。

若有两个弱解，取它们的差 $w\in W$ 作检验函数，两个等式相减给出 $\int_0^1|w'|^2=0$。由于 $w(x)=\int_0^x w'(t)\,dt$，所以 $w=0$。误删边界项相当于解 $\beta=0$ 的问题，唯一解变为 $x-x^2/2$，其右端斜率为零。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 唯一的帽函数 $\phi_1$ 在 $[0,a]$ 上等于 $x/a$。由命题 1.7，
$$
K_{11}=\frac1a+\frac1{1-a}=\frac1{a(1-a)}.
$$
载荷只在 $(0,s)$ 上非零，且 $s<a$，故
$$
b_1=\int_0^s\frac{x}{a}\,dx=\frac{s^2}{2a},
\qquad
U_1=\frac{b_1}{K_{11}}=\frac{s^2(1-a)}2.
$$
矩阵和向量分别是以 $K_{11}$ 和 $b_1$ 为唯一条目的矩阵和向量，离散解为 $U_1\phi_1$。

在命题 1.3 的构造中，本题有 $F(x)=\min(x,s)$，所以
$$
c=\int_0^s t\,dt+\int_s^1 s\,dt=s-\frac{s^2}{2}.
$$
把 $c-F$ 积分，得到连续弱解
$$
u(x)=
\begin{cases}
(s-s^2/2)x-x^2/2,&0\le x\le s,\\
s^2(1-x)/2,&s<x\le1.
\end{cases}
$$
两段在 $s$ 处的一阶导数接合，都是 $-s^2/2$。但 $u'$ 在 $s$ 处的左导数为 $-1$，右导数为 $0$，故 $u$ 在 $s$ 处不可二次求导。因为 $a>s$，$u(a)=s^2(1-a)/2=U_1$。在 $[a,1]$ 上，$u$ 和 $u_h$ 都仿射，并在两个端点取相同的值，所以在这一整段上重合。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 写 $U_i=u_h(x_i)$，其中 $U_0=U_N=0$，并设 $s_i=(U_i-U_{i-1})/h_i$。用帽函数 $\phi_i$ 检验式（1.3），按式（1.4）整理左边，得到
$$
s_i-s_{i+1}=\int_0^1f\phi_i\ge0\qquad(1\le i<N).
$$
不等式用到了 $f$ 几乎处处非负和命题 1.5 中帽函数的非负性。因此斜率不增。

任取内部节点 $x_j$。由于两端值为零，左边各段斜率的长度加权平均为 $U_j/x_j$，右边各段斜率的长度加权平均为 $-U_j/(1-x_j)$。左边每个斜率都不小于右边每个斜率。具体地，两平均之差等于
$$
\frac{U_j}{x_j(1-x_j)}
=\sum_{i=1}^{j}\sum_{m=j+1}^N
\frac{h_i h_m}{x_j(1-x_j)}(s_i-s_m)\ge0.
$$
故 $U_j\ge0$。相邻节点之间是仿射插值，所以整条折线非负。

若 $f$ 不是零元素，则它在一个正测度集合上为正。由于 $N\ge2$，每个单元至少有一个内部端点，因而 $\sum_{i=1}^{N-1}\phi_i$ 在 $(0,1)$ 上处处为正。于是 $\int_0^1 f\sum_i\phi_i>0$，至少有一个斜率差 $s_i-s_{i+1}$ 严格为正，从而 $s_1>s_N$。上面的双重和对每个内部节点都包含 $(i,m)=(1,N)$ 这一严格正项，所以 $U_j>0$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 命题 1.3 给出 $u\in V$，所以各节点值可取，且两端为零。由定义 1.4 和命题 1.5，$I_hu\in V_h\subset V$。对任意 $v_h\in V_h$，记其在 $I_i$ 上的常斜率为 $t_i$。由定义 1.2 的积分表示，
$$
\int_{I_i}(u-I_hu)'v_h'
=t_i\bigl((u-I_hu)(x_i)-(u-I_hu)(x_{i-1})\bigr)=0.
$$
这是因为插值折线在两个端点都取 $u$ 的值。对各段相加便得 $a(u-I_hu,v_h)=0$。而 $u$ 满足式（1.2），所以 $a(I_hu,v_h)=\ell_f(v_h)$ 对每个 $v_h\in V_h$ 成立。命题 1.7 给出 $N\ge2$ 时的离散解唯一性；$N=1$ 时，定义 1.6 之后已知唯一离散解是零。因此 $u_h=I_hu$。

再取任意 $w_h\in V_h$。因为 $u_h-w_h\in V_h$，刚才得到的等式给出 $a(u-u_h,u_h-w_h)=0$。展开平方，交叉项为零，于是
$$
\int_0^1|u'-w_h'|^2
=\int_0^1|u'-u_h'|^2+\int_0^1|u_h'-w_h'|^2.
$$
第二项非负，且为零时 $u_h'-w_h'=0$ 几乎处处。两条折线都属于 $V$，由定义 1.2 的积分表示可得 $u_h=w_h$。因此最小值恰在 $w_h=u_h$ 处取得，且只在那里取得。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解**

这里 $h_e=1$，局部基函数为 $1-x,x$。由命题 2.2，
$$
k_e=\int_0^1(1+x)\,dx=\tfrac32,\qquad
K^{(e)}=\tfrac32\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$
质量矩阵的三个不同条目分别为
$$
\begin{aligned}
M^{(e)}_{11}&=\int_0^1(1+x)(1-x)^2\,dx
=\int_0^1(1-x-x^2+x^3)\,dx=\tfrac5{12},\\
M^{(e)}_{12}&=\int_0^1(1+x)x(1-x)\,dx
=\int_0^1(x-x^3)\,dx=\tfrac14,\\
M^{(e)}_{22}&=\int_0^1(1+x)x^2\,dx=\tfrac7{12}.
\end{aligned}
$$
因此
$$
M^{(e)}=\begin{pmatrix}5/12&1/4\\1/4&7/12\end{pmatrix},\qquad
F^{(e)}=
\begin{pmatrix}\int_0^1 x(1-x)\,dx\\[2pt]\int_0^1 x^2\,dx\end{pmatrix}
=\begin{pmatrix}1/6\\1/3\end{pmatrix}.
$$
两个系数的平均值都是 $3/2$。替换 $a$ 保持了 $\int_0^1 a(x)\,dx$，所以刚度不变。替换 $c$ 后，按常系数公式得到 $\begin{pmatrix}1/2&1/4\\1/4&1/2\end{pmatrix}$，与原质量矩阵的两个对角元都不同。载荷不含 $a,c$，不受替换影响。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解**

三段长度均为 $1$。由命题 2.2，刚度因子依次为 $1,2,1$，质量矩阵全为零，只有第二段有非零载荷 $(1,1)^\top$。按命题 2.3 相加，得到
$$
A=\begin{pmatrix}
1&-1&0&0\\
-1&3&-2&0\\
0&-2&3&-1\\
0&0&-1&1
\end{pmatrix},\qquad
F=\begin{pmatrix}0\\1\\1\\0\end{pmatrix}.
$$
左端值为零，右端值只修正第 $2$ 行。由式 (2.3)，内点方程为
$$
3U_1-2U_2=1,\qquad -2U_1+3U_2=4.
$$
将第一式乘 $3$、第二式乘 $2$ 后相加，得 $5U_1=11$；将第一式乘 $2$、第二式乘 $3$ 后相加，得 $5U_2=14$。所以 $U_1=11/5$、$U_2=14/5$。

三段通量为
$$
q_1=\tfrac{11}{5},\qquad
q_2=2\bigl(\tfrac{14}{5}-\tfrac{11}{5}\bigr)=\tfrac65,\qquad
q_3=3-\tfrac{14}{5}=\tfrac15 .
$$
于是 $q_1-q_2=1=F_1$，$q_2-q_3=1=F_2$。这也可以从组装后的内点行看出：左段刚度贡献为 $a_i(U_i-U_{i-1})$，右段贡献为 $-a_{i+1}(U_{i+1}-U_i)$，两项相加就是通量之差。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解**

两段长度均为 $1$。由命题 2.2，每段的矩阵 $A^{(e)}$ 的对角元是 $1+\lambda/3$，非对角元是 $-1+\lambda/6$。内点对角元是两段对角贡献之和。载荷为零，两端值都是 $1$，所以按式 (2.3)，
$$
2(1+\lambda/3)U_1=-2(-1+\lambda/6),
\qquad U_1=\frac{1-\lambda/6}{1+\lambda/3}.
$$
分母对所有 $\lambda\ge0$ 都为正。因此 $0\le\lambda<6$ 时 $U_1>0$，$\lambda=6$ 时 $U_1=0$，$\lambda>6$ 时 $U_1<0$。这不与正定矛盾：内点矩阵只有一个条目 $2(1+\lambda/3)>0$，而解的符号还取决于移项后的右端。$\lambda>6$ 时，连接内点和端点的非对角元为正，移项后两份边界贡献都是负的。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解**

对任意全节点向量 $Z$，令 $z_h$ 为其连续仿射插值。这里不补零，因为端点也属于待检验的向量。由命题 2.3 的组装恒等式与命题 2.2，
$$
Z^\top AZ=\sum_{e=1}^N k_e(Z_e-Z_{e-1})^2
+\int_{x_0}^{x_N}c z_h^2\,dx .
$$
若 $Z$ 不是常数向量，至少有一对相邻节点值不同，第一项就严格为正。若 $Z$ 是非零常数向量，设其常数值为 $b$，则二次型等于 $b^2\int_{x_0}^{x_N}c(x)\,dx$。所以积分为正时，二次型在所有非零向量上都为正；结合命题 2.3 的对称性，$A$ 正定。

若积分为零，由 $c\ge0$ 和 $0\le\ell_i\ell_j\le1$，每个质量条目的积分都在 $0$ 与 $\int_{x_0}^{x_N}c(x)\,dx$ 之间，所以质量矩阵全为零。每个扩散刚度矩阵的行和为零，组装后有 $A\mathbf1=0$，故 $A$ 不正定。反过来，若 $AZ=0$，则 $Z^\top AZ=0$，上面的相邻差值判据迫使 $Z$ 为常数。因此核恰为 $\{b\mathbf1:b\in\mathbb R\}$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解**

由命题 2.2，两段的刚度因子分别为 $k_1=a_1/h_1$、$k_2=a_2/h_2$。质量和载荷均为零，按命题 2.3 得
$$
A=\begin{pmatrix}
k_1&-k_1&0\\
-k_1&k_1+k_2&-k_2\\
0&-k_2&k_2
\end{pmatrix}.
$$
内点行给出 $(k_1+k_2)U_1=k_1g_0+k_2g_2$，故
$$
U_1=\frac{k_1g_0+k_2g_2}{k_1+k_2}.
$$
把它代入右端行，
$$
(AU)_2=k_2(g_2-U_1)=\frac{k_1k_2}{k_1+k_2}(g_2-g_0),
\qquad
k_{\text{分段}}=\frac{1}{h_1/a_1+h_2/a_2}.
$$
这个恒等式对任意端值成立，不需要除以 $g_2-g_0$。

若整段只用一个线性单元，两个基函数的导数在全段不变。命题 2.2 的积分公式仍适用，即使系数在单元内部跳跃。于是
$$
k_{\text{单段}}=\frac{a_1h_1+a_2h_2}{(h_1+h_2)^2}.
$$
两因子都为正，且
$$
\frac{k_{\text{单段}}}{k_{\text{分段}}}
=\frac{(a_1h_1+a_2h_2)(h_1/a_1+h_2/a_2)}{(h_1+h_2)^2}
=1+\frac{h_1h_2(a_1-a_2)^2}{a_1a_2(h_1+h_2)^2}.
$$
因此 $k_{\text{单段}}\ge k_{\text{分段}}$，当且仅当 $a_1=a_2$ 时取等号。先合并单元会要求整段使用同一个斜率；保留接头再求解，则允许两段通过不同的斜率达到节点平衡。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 原网格上的仿射线段在加密后的每个小单元上仍是仿射的。因此 $u_{\mathrm c}$ 属于加密后的折线空间，且端值与 $u$ 相同。对加密网格应用命题 3.4 的 (3.4)，取候选折线 $s_h=u_{\mathrm c}$，得到所求恒等式。

若只插入节点 $c$，由命题 3.4，两条折线在所有原节点上都取精确解的值。它们在没有被细分的单元上相同，因为两端值相同的仿射函数相同。在 $[a,b]$ 上，差 $u_{\mathrm r}-u_{\mathrm c}$ 的三个节点值依次为 $0,\delta,0$，故它在两小段上的斜率分别为 $\delta/(c-a)$ 和 $-\delta/(b-c)$。能量误差平方的减少量为
$$
\|u_{\mathrm r}-u_{\mathrm c}\|_E^2
=(c-a)\frac{\delta^2}{(c-a)^2}
+(b-c)\frac{\delta^2}{(b-c)^2}
=\delta^2\left(\frac1{c-a}+\frac1{b-c}\right).
$$
特别地，若新节点恰好落在原折线上，这次加密不会减少误差。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 由命题 3.4，$e(x_{i-1})=0$。对 $x\in K_i$，积分并用柯西–施瓦茨不等式，得
$$
|e(x)|^2
=\left|\int_{x_{i-1}}^x e'(t)\,dt\right|^2
\le (x-x_{i-1})\|e'\|_{2,K_i}^2
\le h_i\|e'\|_{2,K_i}^2.
$$
在 $K_i$ 上积分，得到 $\|e\|_{2,K_i}\le h_i\|e'\|_{2,K_i}$。由命题 3.4 的 $u_h=I_hu$、引理 3.5 和命题 3.2，
$$
\|e'\|_{2,K_i}\le h_i\|u''\|_{2,K_i}=h_i\|f\|_{2,K_i}.
$$
合并两式，平方后对各单元求和，即得所求估计。

所给网格的右半段对右边的和没有贡献，因为 $f$ 在那一段为零。其余单元长都为 $1/(2m)$，因而
$$
\|e\|_2\le \frac{1}{(2m)^2}\|f\|_2.
$$
最大单元长始终为 $1/2$，并未趋于零。但右半段上 $u''=-f=0$，精确解在那里已是仿射的，保留这个大单元并不产生误差。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 令 $\ell(x)=(1-x)\eta_0+x\eta_1$。$u_h+\ell$ 有改动后的端值。对任意 $v_h\in V_h$，
$$
a(\ell,v_h)=(\eta_1-\eta_0)\big(v_h(1)-v_h(0)\big)=0.
$$
所以 $u_h+\ell$ 与 $\widetilde u_h$ 满足同一个离散积分等式。二者之差属于 $V_h$，用它测试相减后的方程，得到差的能量范数为零。因此 $\widetilde u_h-u_h=\ell$。直接积分给出
$$
\|(\widetilde u_h-u_h)'\|_2=|\eta_1-\eta_0|,\qquad
\|\widetilde u_h-u_h\|_2
=\left(\frac{\eta_0^2+\eta_0\eta_1+\eta_1^2}{3}\right)^{1/2}.
$$

所给数据下，由命题 3.2 和命题 3.4，$u=u_h=0$，而 $\widetilde u_h=1$。所以误差 $u-\widetilde u_h=-1$ 的导数为零，$L^2$ 范数却为 $1$。这个误差仍与 $V_h$ 中的函数能量正交，但它不属于 $V$。在定理 3.7 的证明中，不能再把误差取作对偶弱方程的测试函数，因此不能由该方程得到 $a(w,e)=\|e\|_2^2$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 函数 $G_y$ 连续、分段仿射且两端为零，故属于 $V$。对 $v\in V$，用 3.1 节的积分公式分别在两段上积分，有
$$
a(v,G_y)=(1-y)\big(v(y)-v(0)\big)-y\big(v(1)-v(y)\big)=v(y).
$$
若 $y$ 是网格节点，则 $G_y\in V_h$。取 $v=e$ 并用命题 3.4 的正交性，得到 $e(y)=0$。

若 $y\in(a,b)$，则 $G_y$ 在其他单元上都是仿射的，所以 $R_y$ 在 $K_i$ 外为零，在 $a,b$ 处也为零。由于 $I_hG_y\in V_h$，由正交性和 (3.1) 得
$$
e(y)=a(e,G_y)=a(e,R_y)=\int_{K_i}fR_y\,dx-a(u_h,R_y).
$$
在 $K_i$ 上，$u_h'$ 为常数，故 $a(u_h,R_y)=u_h'|_{K_i}(R_y(b)-R_y(a))=0$。这就得到所求的积分表达式。

设 $A=R_y(y)$。$R_y$ 在 $[a,y]$ 和 $[y,b]$ 上的斜率依次为 $A/(y-a)$ 和 $-A/(b-y)$。从左斜率到右斜率的变化量与 $G_y$ 的相同，因为减掉的 $I_hG_y$ 在整个单元上斜率恒定。这个变化量为 $-1$，所以
$$
A=\frac{(y-a)(b-y)}{b-a}.
$$
逐段积分线性函数的平方，得 $\|R_y\|_{2,K_i}^2=A^2((y-a)+(b-y))/3$。因此
$$
\|R_y\|_{2,K_i}
=\frac{(y-a)(b-y)}{\sqrt{3(b-a)}}
\le \frac{h_i^{3/2}}{4\sqrt{3}},
$$
其中用了 $(y-a)(b-y)\le h_i^2/4$。对 $e(y)$ 的积分表达式用柯西–施瓦茨不等式，即得点值上界。若 $y$ 是中点，取全区间上的载荷 $f=R_y$，它非零且属于 $L^2(0,1)$。此时积分等于 $\|R_y\|_{2,K_i}^2$，柯西–施瓦茨不等式与中点处的乘积不等式都取等号。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 用单元上的归一化坐标 $s\in[0,1]$，线性函数写成 $(1-s)a+sb$。平方后逐项积分，得
$$
I=h\int_0^1((1-s)a+sb)^2\,ds=\frac h3(a^2+ab+b^2).
$$
端点梯形求积给出 $Q=h(a^2+b^2)/2$。两边所需的差分别是
$$
Q-I=\frac h6(a-b)^2,\qquad I-\frac13Q=\frac h6(a+b)^2.
$$
因此每个单元都满足 $Q/3\le I\le Q$。对单元求和，按命题 4.1 和 4.8 中质量权重的组装方式，$\sum Q=V^\top DV$，而 $\sum I=\|v_h\|_{L^2}^2$。

在绝热离散空间中端点值不受限制。取全部节点值为 $1$，则每个单元都有 $a=b$，右边取等；取节点值 $V_j=(-1)^j$，则每个单元都有 $a=-b$，左边取等。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 两个单元只有一个内节点。式 (4.1) 变成 $U_1^{n+1}=(1-2r)U_1^n$。标量乘法的反复迭代有界当且仅当 $|1-2r|\le1$，故稳定范围为 $0\le r\le1$。保持标量的大小关系则要求 $1-2r\ge0$，故单调范围为 $0\le r\le1/2$。

旧网格取最大稳定步长时，$r=1$。换成 $\widetilde h=h/2$、$\widetilde\tau=\tau/4$ 后，$\kappa\widetilde\tau/\widetilde h^2$ 仍为 $1$。新网格有四个单元。按命题 4.4，其第 $3$ 个正弦模态的内节点向量为
$$
v=(\sqrt2/2,-1,\sqrt2/2)^\top,
$$
对应 $\widetilde h^2\lambda_3=2+\sqrt2$。因此从 $U^0=v$ 出发，每步乘以 $1-(2+\sqrt2)=-1-\sqrt2$，模长按 $1+\sqrt2$ 的倍数增长。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 由命题 4.8 的周期谱，在 $r=1/2$ 时，第 $k$ 个模态的放大倍数是
$$
g_k=1-2\sin^2(k\pi/N)=\cos(2\pi k/N).
$$
$k=0$ 的常数模态倍数为 $1$。当 $N$ 为奇数时，没有整数 $k$ 使 $2\pi k/N=\pi$，故其余倍数的模都严格小于 $1$。它们的幂趋于零，留下的常数为 $\bar U=N^{-1}\sum_{j=0}^{N-1}U_j^0$，即初值在常数模态上的系数。

当 $N$ 为偶数时，另一个模为 $1$ 的倍数出现在 $k=N/2$，其值为 $-1$，向量为 $s_j=(-1)^j$。由于 $D=hI$，初值在 $s$ 上的正交投影是 $as$，其中 $a=N^{-1}\sum_{j=0}^{N-1}(-1)^jU_j^0$。其余模态都衰减，所以
$$
\|U^n-\bar U\mathbf 1-(-1)^n as\|_D\longrightarrow0.
$$
若 $a=0$，便趋于常数向量；若 $a\ne0$，奇、偶两列时间层的极限不同，因此不收敛。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 分片一次函数在单元上的积分是单元长度乘以两个端点值的平均数。求和后，温度函数的积分便是题中的带权和，也就是 $\mathbf 1^\top DU^n$。按命题 4.8，绝热端点的离散刚度满足 $K\mathbf 1=0$；由对称性，$\mathbf 1^\top K=0$。将更新式 $D(U^{n+1}-U^n)=-\tau\kappa KU^n$ 左乘 $\mathbf 1^\top$，可得 $\mathbf 1^\top DU^{n+1}=\mathbf 1^\top DU^n$。

取初值 $U_0^0=1$，其余节点为零。命题 4.8 的端点行给出 $U_0^1=1-2r$，内节点三点式给出 $U_1^1=r$，其余节点仍为零。普通节点和从 $1$ 变为 $1-r$，但带权和仍为 $h/2$。少算的正是端点与内节点不同的权重。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 令 $E^n=W^n-U^n$，并记 $d^{n+1}=W^{n+1}-GW^n$。把数值更新 $U^{n+1}=GU^n$ 从 $W^{n+1}=GW^n+d^{n+1}$ 中减去，得到
$$
E^{n+1}=GE^n+d^{n+1}.
$$
这里用到谱判据：命题 4.4 保证步长满足稳定条件，因而命题 4.3 给出 $\|GE^n\|_D\le\|E^n\|_D$。再使用题设的单步偏差界，得到 $\|E^{n+1}\|_D\le\|E^n\|_D+\tau\varepsilon$。逐步相加便有
$$
\|E^n\|_D\le\|E^0\|_D+n\tau\varepsilon
\le\|W^0-U^0\|_D+T\varepsilon.
$$

由练习 4.1 的右侧不等式，节点差 $E^n$ 所对应的函数 $R_hu(\cdot,t_n)-u_h^n$，其 $L^2$ 范数不超过 $\|E^n\|_D$。第 4.5 节在题设正则性下引用的静态 $L^2$ 估计给出 $\|u(\cdot,t_n)-R_hu(\cdot,t_n)\|_{L^2}\le C_Lh^2M$。两项相加即得所求。谱判据只控制了已有误差经过 $G$ 后的大小，并没有给出新偏差 $d^{n+1}$ 的界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** $\ell$ 的二阶差分为零，且 $\ell_0=a$、$\ell_N=b$。代入式（5.2）可见，以 $\ell$ 为旧温度时，新温度仍为 $\ell$。将 $V$ 的更新与这个更新相减，由命题 5.2 的同端值缩减不等式，
$$
\|W-\ell\|_\infty\le\|V-\ell\|_\infty.
$$

具体数据给出 $h=1$、$r=1$。把两端温度移到右端，式（5.2）成为
$$
3W_1-W_2=1,\qquad -W_1+3W_2=4.
$$
解得 $W_1=7/8$、$W_2=13/8$。内点温度的无穷范数由零增至 $13/8$，因为非零端温可以向内点供热。这里 $\ell$ 的内点值为 $(2,3)$，相对于 $\ell$ 的无穷范数却由 $3$ 降至 $11/8$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 对 $n=0,\ldots,m-1$ 应用命题 5.5，取 $V=U^n$、$W=U^{n+1}$。相加时，中间各步的平方范数相消，得到
$$
\|U^m\|_h^2+
\sum_{n=0}^{m-1}\|U^{n+1}-U^n\|_h^2+
2\tau\kappa\sum_{n=0}^{m-1}|U^{n+1}|_{1,h}^2
=\|U^0\|_h^2.
$$

由于 $X_0=0$，从左端到第 $j$ 个内点累加边差分，再用柯西–施瓦茨不等式，得
$$
|X_j|^2
=\left|\sum_{i=0}^{j-1}h(D_hX)_i\right|^2
\le \left(\sum_{i=0}^{j-1}h\right)
     \left(\sum_{i=0}^{j-1}h(D_hX)_i^2\right)
\le L|X|_{1,h}^2.
$$
乘 $h$ 后对内点求和，利用 $h(N-1)\le L$，得到 $\|X\|_h^2\le L^2|X|_{1,h}^2$。在单步式（5.4）中舍去跳变量的平方，并用刚证得的下界估计边差分项，有
$$
(1+2\tau\kappa/L^2)\|U^{n+1}\|_h^2\le\|U^n\|_h^2.
$$
逐步应用此式，再取平方根，即得所求估计。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 当 $0<z\le2$ 时，$R_{\mathrm{CN}}(z)\ge0$，通分可得
$$
R_{\mathrm{BE}}(z)-|R_{\mathrm{CN}}(z)|
=\frac{z^2}{(1+z)(2+z)}>0.
$$
当 $z>2$ 时，$|R_{\mathrm{CN}}(z)|=(z-2)/(z+2)$，因而
$$
R_{\mathrm{BE}}(z)-|R_{\mathrm{CN}}(z)|
=\frac{-z^2+2z+4}{(1+z)(2+z)}.
$$
分子的两个根为 $1-\sqrt5$ 和 $1+\sqrt5$，在 $z>2$ 的范围内，它到 $1+\sqrt5$ 为止非负。合并两段，所求范围是 $0<z\le1+\sqrt5$，唯一等号点是 $z=1+\sqrt5$。

为比较精确因子，先由 $e^z>1+z$（$z>0$）得到 $e^{-z}<R_{\mathrm{BE}}(z)$。当 $0<z<2$ 时，令 $F(z)=\log R_{\mathrm{CN}}(z)+z$，并取 $F(0)=0$。求导得
$$
F'(z)=1-\frac{1}{1-z^2/4}<0.
$$
所以 $F(z)<0$，即 $R_{\mathrm{CN}}(z)<e^{-z}$。在这段范围内，Crank–Nicolson 把振幅压得比精确推进略小，后退 Euler 则保留得略多。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 由式（5.5），两个内点满足 $BW=(2I-B)V$，其中
$$
B=I+\tfrac{\tau}{2}A_h=
\begin{pmatrix}1+r&-r/2\\-r/2&1+r\end{pmatrix},
\qquad
D=\det B=1+2r+\tfrac34r^2>0.
$$
因此更新矩阵为
$$
G=2B^{-1}-I
=\frac1D
\begin{pmatrix}
1-\tfrac34r^2&r\\
r&1-\tfrac34r^2
\end{pmatrix}.
$$
矩阵的各项都非负，就会把非负向量变成非负向量；反过来，取旧向量为两个坐标单位向量，得到的正是矩阵的两列，所以保非负也要求各项非负。非对角项在 $r>0$ 时为正，故所求范围恰为 $0<r\le 2/\sqrt3$。等号处对角项为零；再增大 $r$，以 $(1,0)$ 为旧温度便会得到负的第一分量。

当 $r=1$ 时，$G$ 的对角项为 $1/15$，非对角项为 $4/15$，所以
$$
G(1,-1)^{\mathsf T}=-\tfrac15(1,-1)^{\mathsf T}.
$$
这个模态的旧向量本来就有负分量，不属于保非负结论要求的输入。矩阵各项非负，并不要求每个模态的振幅因子都非负。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 由命题 5.7，令 $c_N=\cos^2(\pi/(2N))$，则最高频的特征值及一步参数为
$$
\lambda_{N-1}=4N^2c_N,\qquad z_N=\tau\lambda_{N-1}=4Nc_N.
$$
由于 $c_N\to1$，精确推进到 $T=1$ 的振幅 $e^{-4N^2c_N}$ 趋于零。后退 Euler 的振幅为 $(1+z_N)^{-N}$，也趋于零，因为它不超过 $(1+z_N)^{-1}$。

对充分大的 $N$，$z_N>2$。Crank–Nicolson 的单步因子为负，绝对值为 $1-4/(z_N+2)$。于是
$$
N\log |R_{\mathrm{CN}}(z_N)|
=-\frac{4N}{z_N+2}+O\!\left(\frac{N}{(z_N+2)^2}\right)
\longrightarrow -1.
$$
所以末时刻振幅的绝对值趋于 $e^{-1}$，符号为 $(-1)^N$。偶数 $N$ 的子列极限为 $e^{-1}$，奇数 $N$ 的子列极限为 $-e^{-1}$，整个序列没有极限。

命题 5.7 的时间阶是在固定网格、固定模态下得到的，此时减小 $\tau$ 会使 $\lambda_k\tau\to0$。本题虽然也有 $\tau\to0$，却同时加密网格并一直选最高频，结果 $z_N\to\infty$。两者比较的是不同的极限。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 两段长度为 $h_1=1/3,h_2=2/3$。帽函数在每一段的积分都是该段长度的一半，因此
$$
F(\phi_1)=3\cdot\frac16+\frac32\cdot\frac13=1.
$$
记中点以外的这个内结点值为 $U=u_h(1/3)$。斜率为 $3U$ 和 $-3U/2$，定义 6.3 给出 $J_1=2(-3U/2-3U)=-9U$。由命题 6.6，$J_1=-1$，故 $U=1/9$。

两段的体项平方分别为
$$
\rho_1^2=\frac{(1/3)^2}{2}\cdot9\cdot\frac13=\frac16,\qquad
\rho_2^2=\frac{(2/3)^2}{2}\cdot\frac94\cdot\frac23=\frac13.
$$
由定义 6.7，$\ell_1=(3+3/2)^{-1}=2/9$，分给每个单元的结点贡献都是 $\tfrac12\cdot\tfrac{2/9}{2}\cdot 1=1/18$。所以 $\eta_1^2=2/9$，$\eta_2^2=7/18$。只按这个指示量选择，应优先加密右段。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 有 $\phi_1(1-x)=\phi_1(x)$，而 $f(1-x)=-f(x)$。在积分中换元 $x\mapsto 1-x$，得到 $F(\phi_1)=-F(\phi_1)$，故 $F(\phi_1)=0$。写 $u_h=U\phi_1$，离散方程给出 $U A(\phi_1,\phi_1)=0$。帽函数的能量范数非零，因此 $U=0$，跳跃也为零。

两次积分 $u''=1-2x$ 并令两端值为零，得到
$$
u(x)=-\frac{x^3}{3}+\frac{x^2}{2}-\frac{x}{6}
=\frac{x(1-x)(2x-1)}6.
$$
由于 $u_h=0$，能量误差的平方是
$$
\begin{aligned}
\|u-u_h\|_E^2
&=\int_0^1(-x^2+x-1/6)^2\,dx\\
&=\frac15-\frac12+\frac49-\frac16+\frac1{36}
=\frac1{180}.
\end{aligned}
$$
这里的零跳跃来自载荷在帽函数下正负抵消，不是载荷在单元内部为零。实际误差严格为正。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 记 $b_i=h_i\|f\|_{L^2(K_i)}$，于是 $\rho^2=\sum_i b_i^2/a$。帽函数在相邻单元 $K_i$ 上从 $0$ 线性升到 $1$ 或从 $1$ 降到 $0$，平方积分都是 $\int_0^{h_i}(t/h_i)^2\,dt=h_i/3$。由命题 6.6 和柯西–施瓦茨不等式，
$$
|J_j|\le \frac1{\sqrt3}
\left(\frac{b_j}{\sqrt{h_j}}+\frac{b_{j+1}}{\sqrt{h_{j+1}}}\right).
$$
再对括号内的两项使用柯西–施瓦茨不等式，结合 $\ell_j^{-1}=1/h_j+1/h_{j+1}$，得到
$$
\ell_j|J_j|^2\le \frac13(b_j^2+b_{j+1}^2).
$$
两边除以 $a$ 后对内结点求和。每个单元最多邻接两个内结点，所以右边至多为 $2\rho^2/3$；无内结点时左边是零。定义 6.7 把每个内结点的贡献恰好计入全局量一次，因此 $\eta^2\le \rho^2+2\rho^2/3=5\rho^2/3$。

不能任意替换 $u_h$。例如在任一两单元网格上取 $f=0$、$w=\phi_1$。此时 $\rho=0$，但 $J_1=-a(1/h_1+1/h_2)\ne0$，第一个不等式不成立。这个 $w$ 不满足帽函数平衡。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 命题 6.8 给出 $e(x_{i-1})=e(x_i)=0$。在 $K_i$ 内，$u''=-c_i/a$，而 $u_h''=0$。满足相同二阶导数和两端值的二次多项式是
$$
e(x)=\frac{c_i}{2a}(x-x_{i-1})(x_i-x).
$$
确实，两者的差在单元内二阶导数为零，因而是一次多项式，又在两端为零，所以差恒为零。令 $m_i=(x_{i-1}+x_i)/2$，则 $e'(x)=c_i(m_i-x)/a$，从而
$$
a\int_{K_i}|e'|^2\,dx
=\frac{c_i^2}{a}\int_{-h_i/2}^{h_i/2}t^2\,dt
=\frac{c_i^2 h_i^3}{12a}
=\frac{\rho_i^2}{12}.
$$

例如，取 $L=a=1$、网格 $0,\tfrac12,1$，令左段载荷为零，右段载荷为 $1$。上式给出的左段误差为零。但由命题 6.6，$J_1=-\int_{1/2}^1\phi_1\,dx=-1/4$，且 $\ell_1=1/4$。所以 $\eta_1^2=\tfrac12\cdot\tfrac14\cdot(\tfrac14)^2=1/128>0$。这是因为左段分到了由相邻载荷产生的结点贡献。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 单元两端都固定为零，所以 $V_h=\{0\}$，对每个 $m$ 都有 $u_h=0$。令 $k_m=2\pi m$，则
$$
u(x)=\frac{\sin(k_m x)}{k_m^2}
$$
满足 $-u''=f_m$ 及齐次端点条件。单元长为 $1$，没有结点贡献，故由定义 6.7，
$$
\eta^2=\int_0^1\sin^2(k_m x)\,dx=\frac12.
$$
另一方面，$u'(x)=\cos(k_m x)/k_m$，所以
$$
\|u-u_h\|_E^2=\frac1{k_m^2}\int_0^1\cos^2(k_m x)\,dx
=\frac1{2k_m^2}.
$$
指示量始终为 $1/\sqrt2$，而它与能量误差之比为 $k_m=2\pi m$，随 $m$ 增大而无界。因此，即使网格和系数都固定，也不存在所要求的载荷无关常数。这个反例不否定命题 6.8；它否定的是反方向的不等式。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 此时 $J_T=hI_2$，三个梯度是 $h^{-1}(-1,-1),h^{-1}(1,0),h^{-1}(0,1)$，$|T|=h^2/2$。所以
$$
S_T=\frac12\begin{pmatrix}2&-1&-1\\-1&1&0\\-1&0&1\end{pmatrix},
\qquad
M_T=\frac{h^2}{24}\begin{pmatrix}2&1&1\\1&2&1\\1&1&2\end{pmatrix}.
$$
刚度的面积因子 $h^2$ 抵消两个梯度各自的 $h^{-1}$，质量没有梯度，故随面积缩放。交换顶点等于交换两个对应的基函数，只需同时对行和列做相同的交换，无须重算积分。在这个等边长的直角例子里，交换第 $2,3$ 行并交换对应的列后，数值矩阵碰巧原样返回。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 用 (7.1) 的两个再生公式，
$$
\sum_i (b\cdot p_i+c)\lambda_i(x)
=b\cdot\left(\sum_i p_i\lambda_i(x)\right)+c\sum_i\lambda_i(x)
=b\cdot x+c.
$$
因此单元插值的梯度处处为 $b$。按刚度二次型的定义，离散能量就是 $\int_T b^{\mathsf T}C_Tb=|T|b^{\mathsf T}C_Tb$。常数 $c$ 不影响梯度。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 此三角形面积为 $1/2$。由顶点值条件可直接得到 $\nabla\lambda_1=(-1/2,-1),\nabla\lambda_2=(1/2,-1),\nabla\lambda_3=(0,2)$。所以 $w_{12}=-(1/2)(-1/4+1)=-3/8$，而 $w_{13}=w_{23}=1$。用边差的能量式，
$$
v^{\mathsf T}S_Tv=(-3/8)(1-(-1))^2+1(1-0)^2+1((-1)-0)^2=\tfrac12.
$$
用梯度也一样：$v_1\nabla\lambda_1+v_2\nabla\lambda_2=(-1,0)$，故面积乘梯度范数平方为 $1/2$。负权边并没有让合法的三个边差失去整体非负性。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 按参考顶点顺序，载荷值为 $(1,3,0)$，和为 $4$，所以第 $i$ 项为 $|T|(4+f(p_i))/12=(4+f(p_i))/24$。所得载荷向量为 $(5,7,4)^{\mathsf T}/24$，总和 $16/24=2/3$。另一方面，$f=\sum_i f(p_i)\lambda_i$，积分为 $(1+3+0)|T|/3=2/3$。把每个顶点值直接乘 $|T|/3$ 会给 $(1,3,0)^{\mathsf T}/6$，只保住了总和，不给相同的单项；例如顶点三的精确载荷不是零，因为它的帽函数和正载荷在三角形内部有重叠。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 对非零向量 $z=(z_1,z_2)^{\mathsf T}$，$z^{\mathsf T}C_Tz=(z_1+z_2)^2+z_1^2+z_2^2>0$。将三个梯度 $(-1,-1),(1,0),(0,1)$ 代入 (7.2)，得
$$
S_T=\frac12\begin{pmatrix}6&-3&-3\\-3&2&1\\-3&1&2\end{pmatrix}.
$$
直角在顶点一，所对边是 $2,3$；这两个梯度在通常内积中正交，在 $C_T$ 所定的内积中内积却为 $1$，所以该条目的值为 $1/2$。余切公式 (7.3) 的各向同性假设不能删掉。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 方形等比放大不改角度，故四条连接中心的边权仍各为 $1$，中心行是 $4u_{c}-\sum_{j\in\mathcal C}u_i=b_{c}$。$f=0$ 时右端为零，四角值之和为 $1$，得中心值 $1/4$。当四角都为零且 $f=2$ 时，每个三角形贡献 $2(L^2/4)/3=L^2/6$，合为 $2L^2/3$，除以 $4$ 得 $L^2/6$。齐次方程的这一次计算只涉及不随尺度变化的刚度权重；给定的面载荷密度虽然没变，但总量按面积增大。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** $\cot(2\pi/3)=-1/\sqrt3,\ \cot(\pi/3)=1/\sqrt3$，所以等系数时两项正好抵消，权重为 $0$。将钝角侧系数增至 $2$，得 $w_{ij}=(2(-1/\sqrt3)+1/\sqrt3)/2=-1/(2\sqrt3)$。若这条边至少有一端是内点，定理 8.2 的充分条件不再满足；若它是两端皆为边界的内边，该定理本来就不检查它。无论哪种情形，仅凭一个负权都不能判一个给定数值解出现负值，例如零边界与零载荷仍给出零解。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 三个顶点的 $xy$ 都是零，所以 $I_Tu=0$，误差梯度为 $(y,x)$。把 $x=h\xi,\ y=h\eta$ 代入，积分为
$$
h^4\int_{\widehat T}(\xi^2+\eta^2)\,d\xi\,d\eta=h^4/6.
$$
因此 $h$ 缩半时平方积分乘 $1/16$，其平方根正比于 $h^2$。以 $a_T=1$ 检查 (8.4)，这里 $h_T=\sqrt2 h,\ d_T=h/\sqrt2,\ \gamma_T=2,\ H_T=1,\ |T|=h^2/2$，单元的梯度范数上界为 $(3/2)|T|^{1/2}\gamma_T h_T H_T=3h^2$。它不是准确常数，但幂次和真实误差一致。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 常数函数的梯度为零，故常数 $m$ 和 $M$ 都满足内部右端为零的方程，各自以同一常数作为全部边界值。定理 8.2 将解与这两个常数的边界值依次比较，给出 $m\le u_h\le M$。若只知内部 $b_i\le0$，和 $M$ 比较仍成立，但不能再与 $m$ 的内部右端 $0$ 按原来的方向比较。反例取例 8.3 的网格、全零边界和 $f=-1$：由线性性中心值为 $-1/12$，小于边界最小值 $0$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 共形细化把粗三角形分为细单元，同一仿射函数限制到每个细单元仍仿射，且连续与边界条件保持，所以 $u_H\in V_h$。于是在细空间的 (8.3) 中取 $v_h=u_H$，立即得到所求式。它只来自能量正交及空间嵌套，不用任何边权的符号。若空间不嵌套，通常不能把 $u_H$ 作为测试空间里的近似直接代入；误差展开还会有 $2\mathcal A(u-u_h,u_h-u_H)$，没有正交保证它为零。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 下三角形（$y\le x$）的梯度是 $(1,0)$，外法向是 $(-1,1)/\sqrt2$；上三角形梯度是 $(0,1)$，外法向是 $(1,-1)/\sqrt2$。故外法向导数和为 $J_E=-\sqrt2$。对角线长 $\sqrt2$，于是 $\|J_E\|_E^2=2\sqrt2$，再乘 $h_E=\sqrt2$，得到边指标平方的完整贡献 $4$。按 (9.1) 分配时，两边各承担 $2$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 从参考三角形作仿射换元，$\int_T\lambda_1\lambda_2\lambda_3=|T|/60$，因此 $\int_T b_T/|T|=27/60=9/20$。对一条边以 $t$ 从零走到一，两个端点的重心坐标分别为 $t,1-t$，故
$$
\int_E b_E/|E|=\int_0^1 4t(1-t)\,dt=2/3 .
$$
若 $p$ 是常数，则分别有 $\int_T b_Tp^2=(9/20)\|p\|_T^2$、$\int_E b_Ep^2=(2/3)\|p\|_E^2$，给出了与三角形和边大小无关的正下界。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 记中心帽函数为 $\phi$。每块三角形面积 $1/4$、以一条外边为底且高 $1/2$，故 $|\nabla\phi|=2$。因此 $(\nabla\phi,\nabla\phi)=4$，$(1,\phi)=4(1/4)/3=1/3$，中心值为 $1/12$。相邻单元的梯度都朝各自外边的内法向，大小为 $1/6$；在一条从角点到中心的内边上，外法向贡献各为 $1/(6\sqrt2)$。例如相邻底边、右边单元的梯度分别是 $(0,1/6)$、$(-1/6,0)$，外法向分别为 $(1,1)/\sqrt2$、$(-1,-1)/\sqrt2$。故四条内边的跳跃都为 $1/(3\sqrt2)$。每条内边长 $1/\sqrt2$，完整边项为 $(1/2)(1/18)=1/36$；每块三角形的直径为一，全网格体项为一。相加得 $\eta_h^2=1+4/36=10/9$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 四三角形体项之和 $(1,\phi)=1/3$。在每条内边上帽函数从零线性变到一，故 $\int_E\phi=|E|/2=1/(2\sqrt2)$。由前题 $J_E=1/(3\sqrt2)$，每条配对是 $1/12$，四条合计 $1/3$。式 (9.2) 的体项减边项恰为零；它约束的是一个测试函数下的加权合计，并未给每条内边单独的零跳跃条件。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 单元 Poincaré 不等式给 $\|f-f_T\|_T\le Ch_T\|\nabla f\|_T$，所以
$$
\operatorname{osc}_h^2=\sum_T h_T^2\|f-f_T\|_T^2
\le C^2\sum_T h_T^4\|\nabla f\|_T^2
\le C^2 h_{\max}^4\|\nabla f\|_2^2 .
$$
开平方即得结论。仅有 $f\in L^2$ 时，均值和振荡仍然有定义，但不能用一个平方可积梯度推出第一步的量化界。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 总平方指标是 $18$，阈值 $18\cdot3/5=54/5$。取最大一项 $9$ 不够，再任选一项 $4$，以两个单元达到 $13$。用阈值给 $r=1-(1-1/2)(3/5)=7/10$；用实际标记比例 $13/18$ 则得 $r=1-(1/2)(13/18)=23/36$。这两个因子都是旧解指标**平方**的上界，不是指标本身的倍数。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 四个子块均与父三角形相似且直径减半，体残差的积分在子块之间分配，故体项之和乘 $1/4$。每条旧内边分两段且各段长减半，跳跃仍是原常数，平方积分分作两段，因此边项之和乘 $1/2$。旧三角形内部新增的边，两侧仍用同一个旧仿射函数，所以跳跃为零，没有附加贡献。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 两空间嵌套，$u_H-u_h\in V_H$。用它测试新网格 Galerkin 方程并与连续变分方程相减，得 $(\nabla(u-u_H),\nabla(u_H-u_h))=0$。展开 $u-u_h=(u-u_H)+(u_H-u_h)$ 的能量平方，即得 $E_h^2=E_H^2+\|\nabla(u_H-u_h)\|_2^2$。若 $E_h=E_H$，则两份离散解的差梯度为零；它们都满足零端边界，差由 Poincaré 不等式为零。这个结论不保证细化前后的估计器相同。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 由 (10.2) 得 $r=1-(1-1/2)/2=3/4$；从 (10.4) 得 $r'=(7/6)(3/4)=7/8$、$C_\delta=(1+6)C_{\rm stab}^2=7$。$\lambda C_\delta=1/2\le1$，故定理 10.3 的证明给
$$
\kappa=1-\frac{(1/14)(1/8)}{1+1/14}=1-\frac1{120}=\frac{119}{120}.
$$
它是对组合量的保守上界，不是每次估计器或误差恰好乘这个系数。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 初始组合量 $Q_0=E_0^2+\lambda\eta_0^2$ 不必已知，因为可靠性给 $Q_0\le B=(C_{\rm rel}^2+\lambda)\eta_0^2$。由 (10.5)，$E_m^2\le Q_m\le\kappa^m B$。若 $B\le\tau^2$，不必迭代；否则选择
$$
m=\left\lceil\frac{\log(B/\tau^2)}{-\log\kappa}\right\rceil
$$
步即可保证 $E_m\le\tau$。实际可在任一步验证 $C_{\rm rel}\eta_m\le\tau$，满足时即可由可靠性提前停；该判据不需要知道精确解，也未假设保守的理论步数一定用满。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 约束给 $x_1=5$；两个主方程是 $p=3$、$2x_2=4$，于是 $x=(5,2)^{\mathsf T}$。可行方向为 $(0,z)$，能量差恰为 $z^2$，故是唯一极小点。这里 $A$ 没有逆，但其零特征方向已在约束中被固定。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 两约束必须满足 $g_2=2g_1$，所以 $(1,3)^{\mathsf T}$ 不可行。对 $(1,2)^{\mathsf T}$，第一约束固定 $x_1=1$，主方程第二项给 $x_2=0$。主方程第一项是 $1+p_1+2p_2=0$，故 $p=(-1-2t,t)^{\mathsf T}$，$t\in\mathbb R$。主向量唯一但乘子相差一个 $B^{\mathsf T}$ 核向量。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** $S=1/2+4/8=1$，故 $\beta=1$。$BA^{-1}f=1$，所以 $p=1-1/2=1/2$。再算 $x=A^{-1}(3/2,-1)^{\mathsf T}=(3/4,-1/8)^{\mathsf T}$，代回 $Bx=3/4-1/4=1/2$。当 $p=1$ 时取 $A^{-1}B^{\mathsf T}p=(1/2,1/4)^{\mathsf T}$，即按 $A$ 内积配对达到 Cauchy–Schwarz 等号。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 约束给 $x_2=0$，主方程第一项给 $x_1=0$，第二项为 $\epsilon p=1$，所以 $p=1/\epsilon$。$S=\epsilon^2$，$\beta=\epsilon$。每个正 $\epsilon$ 都有唯一解，但取固定的单位右端就可令乘子趋于无穷，不能据每个矩阵可逆推出统一的解界。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 第二行给 $x_1=g$；第一行的两个分量给 $x_1+p=f_1$ 和 $-x_2=f_2$，故任意右端都唯一可解。取零右端得 $(x,p)=(0,0)$，但在可行线上 $x=(0,z)$ 有 $J(x)=-z^2/2$，既不是在零处极小，甚至没有有限下界。约束上正定是极小性所需的条件，不能把驻点的代数可逆性当作它。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 参考三角形 $2|K|=1$，直接用 $\sigma=2\phi_0-\phi_1+3\phi_2=(4x_1+1,4x_2-3)$。散度是八，积分为四，等于 $2-1+3$。例如 $e_1$ 是 $x_1=0$，外法线 $(-1,0)$，场在其上的法分量为负一，边长一，积分确为负一。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 两格面积都是 $1/2$，源总量各为一和负一。公共边从第一格流向第二格的量取一，则第一格外向和为一，第二格按自己的外向计为负一，均符合条件；由边通量基函数可以还原局部场。若第二格源也为二，内部通量在总和中相消，外边却无流出，而总源为二，违反区域整体收支，不存在这样的通量。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 两叶把自身源直接送往 $B$，分别是二和四。$B$ 将流入六加自身负一，向外送五；它的外向和是 $5-2-4=-1$。树上的量在非树边为零的规定下唯一，但一旦允许非树边，题目不给它们的值，通常可以绕邻接图中的环加同一循环通量而不改每格外向和，因此不能由散度普遍推出唯一通量。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 用 $\phi_i=x-v_i$ 得每个质量条目为 $1/6-(v_i+v_j)\cdot(1/6,1/6)+v_i\cdot v_j/2$，故
$$
A=\begin{pmatrix}1/6&0&0\\0&1/3&-1/6\\0&-1/6&1/3\end{pmatrix}.
$$
每个基函数的散度积分是一，源积分 $2|K|=1$。于是边通量列向量 $q$ 满足 $Aq=u_h\mathbf1$、$\mathbf1^{\mathsf T}q=1$。因为 $A\mathbf1=\mathbf1/6$，得 $q=6u_h\mathbf1$，所以 $u_h=1/18$，三通量都为 $1/3$。得到的场是 $(x_1-1/3,x_2-1/3)$，其散度恰为二。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** $\sigma=\phi_0-\phi_1=(1,0)$ 的边通量为 $(1,-1,0)$，散度为零，所以第二行通过。第一行若取 $\tau_h=\sigma$，乘子项因其散度为零而消失，剩 $\int_K|\sigma|^2\,dx=1/2\ne0$，故此场不能是解。零场既守恒又在所有守恒场中能量最小，混合方程选的是它。

</div>


## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 在 $e_i$ 上 $\lambda_i=0$，而另外两条边的中点各有一端为 $v_i$，其 $\lambda_i$ 为 $1/2$。故所述三处取值成立。每个重心坐标的格平均是 $1/3$（例如从参考三角形积分后作仿射换元），所以 $1-2\lambda_i$ 的格平均也为 $1/3$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 重心为 $(1/3,1/3)$；在参考三角形上每个坐标的二阶矩平均为 $1/6$，所以 $I_K/|K|=2(1/6-1/9)=1/9$。由 $w_h=0$ 得 $u_h=2/(4\cdot9)=1/18$。沿两条坐标轴的外单位法向分别是 $(-1,0)$ 或 $(0,-1)$，相应的法向分量都为 $1/3$，边长均为一。斜边单位法向为 $(1,1)/\sqrt2$，其上 $\sigma_h\cdot n=(x_1+x_2-2/3)/\sqrt2=1/(3\sqrt2)$，乘边长 $\sqrt2$ 得同样的外向通量 $1/3$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 唯一的内部边基函数是 $\psi=1-2|x_1-x_2|$，写 $w_h=a\psi$。逐格梯度的模平方为 $8$，整个面积为一；每格上 $\psi$ 的平均值为 $1/3$。所以 $8a=(f_1+f_2)/6$，即 $a=(f_1+f_2)/48$。第一格重心是 $(2/3,1/3)$，共享边的外单位法向为 $(-1,1)/\sqrt2$。由（13.2），$-\nabla_h w_h$ 在此的外向通量积分为 $-4a$；补偿项的外向通量积分为 $f_1/6$，因为 $(x-x_K)\cdot(-1,1)=1/3$。合为 $(f_1-f_2)/12$，正值代表从第一格流向第二格。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 此时 $a=0$，两格的通量分别为 $x-(2/3,1/3)$ 与 $-x+(1/3,2/3)$。在 $x=(s,s)$ 的对角线上，沿同一个单位切向 $(1,1)/\sqrt2$ 分别取内积，得到 $(2s-1)/\sqrt2$ 与 $(1-2s)/\sqrt2$。除 $s=1/2$ 外，两者不同；尽管按相反的外法向记录时两个边通量积分之和为零。法向匹配不能用来推出切向匹配。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 设 $a_i=v_i-x_K$，则 $\sum_i a_i=0$、$x-x_K=\sum_i\lambda_i a_i$。参考三角形积分再仿射换元，给出格平均 $\overline{\lambda_i^2}=1/6$、$\overline{\lambda_i\lambda_j}=1/12$（$i\ne j$）。因此
$$
I_K/|K|=\tfrac16\sum_i|a_i|^2+\tfrac1{12}\sum_{i\ne j}a_i\cdot a_j
=\tfrac1{12}\sum_i|a_i|^2
=\tfrac1{36}\sum_{i<j}|v_i-v_j|^2 .
$$
最后一步用 $\sum_i a_i=0$ 展开。混合势的修正为 $\overline f_K$ 乘以边长平方和再除以 $144$，所以固定源密度下整体尺寸放大 $s$ 倍，修正乘 $s^2$。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 真解 $u=x(1-x)$，其真通量为 $\sigma=2x-1$。能量误差的平方是 $\int_0^1(1-2x)^2dx=1/3$，通量误差平方为 $c^2$。而
$$
\|q+v'\|_2^2=\int_0^1(2x-1+c)^2\,dx=\tfrac13+c^2,
$$
因 $\int_0^1(2x-1)\,dx=0$，交叉项消去。这验证了恒等式；在 $c=0$ 上界最小且恰等于真实能量误差 $1/\sqrt3$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 若 $\operatorname{div}q=f$，则 $r=q-\sigma$ 无散度，而 $\sigma=-\nabla u$ 且 $u$ 零边值。因此 $(r,\sigma)=0$，所以 $\|q\|_2^2=\|\sigma\|_2^2+\|r\|_2^2$；也可直接用（14.1）令 $v=0$。于是唯一最小者是 $\sigma$，加非零无散度场 $r$ 后平方范数严格增加 $\|r\|_2^2$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 两格的逐格梯度分别为 $(-2,2),(2,-2)$，故 $\|\nabla_h w\|_2^2=8$。通量 $q$ 无散度，$\|q\|_2^2=1/3$。在第一格的 $x_2$ 积分为 $1/6$，第二格为 $1/3$，所以
$$
(q,\nabla_h w)=2\cdot\tfrac16-2\cdot\tfrac13=-\tfrac13 .
$$
因此 $\|q+\nabla_h w\|_2^2=8+1/3-2/3=23/3<8$。尽管通量平衡（且真解为零），它不能给这个非共形势的逐格梯度误差提供无修正上界。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 此时 $f_h=1/3$，没有内部边自由度，故 $w_h=0$，$q_h=(x-(1/3,1/3))/6$。用第 13.2 题的 $I_K/|K|=1/9$ 得
$$
\|q_h+\nabla v\|_2^2=I_K/36=1/648 .
$$
而 $h_K=\sqrt2$，$\|f-f_h\|_2^2=|K|(1/6-1/9)=1/36$，第二项是 $\sqrt2/6$。因此（14.2）给出 $\|\nabla(u-v)\|_2\le1/(18\sqrt2)+\sqrt2/6$。第一项来自局部守恒重构，第二项衡量格平均没有保留的载荷。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 由弱式，
$$
(f,\phi)-(\nabla v,\nabla\phi)=(\nabla(u-v),\nabla\phi).
$$
所以左边的绝对值除以 $\|\nabla\phi\|_2$ 是能量误差的下界。非零零边值测试函数的梯度范数为正。区间帽函数的积分为 $1/2$、导数在前半段为 $2$ 后半段为 $-2$，故当 $f=2,v=0$ 时分子为一、分母为二，得到下界 $1/2$。它低于第 14.1 题的精确误差 $1/\sqrt3$；若测试梯度恰与误差梯度共线，下界就会取等。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 交换标号后 $[w],[v]$ 分别变为其相反数；$\nabla w^++\nabla w^-$ 本身不变，但法向反转，故 $\{\partial_n w\},\{\partial_n v\}$ 也各乘 $-1$。三个边乘积都包含两个反号，所以均不变；单元积分与标号无关。定向通量 $\widehat j_e$ 两项分别反号，但某一物理单元要把通量转换为本单元外法向的符号也同时反号，因此这个单元实际读出的外流不变。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 两个三角形的面积都是 $1/2$，边长平方和为 $1+1+2=4$，所以 $C_{\rm tr}=4/(1/2)=8$。定理要求 $\sigma>16$，例如整数 $\sigma=17$ 足够。这个阈值不是必要的。保留法向上的投影来重算迹和：每个单元两条互相垂直的边界边共贡献 $|\nabla v_h|^2$；内边长为 $\sqrt 2$，平方凸性给到每个单元的贡献不超过 $|\nabla v_h\cdot n_e|^2\le |\nabla v_h|^2$。因此迹和至多为 $4G(v_h)$。在同一 Young 估计中以 $4$ 代替 $8$，即得 $a_h(v_h,v_h)\ge G(v_h)/2+(\sigma-8)J(v_h)$；例如 $\sigma=9$ 已足够。这也没有声称找到了最小的罚参数。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 取每个单元均常为一。单元梯度为零，内边跳量为零，但边界因齐次 Dirichlet 记账有 $[v_h]=1$，所以 $J(v_h)>0$、$\|v_h\|_{\rm DG}>0$。所有平均法导数为零，故当 $\sigma=0$ 时 $a_h(v_h,v_h)=0$，不存在正强制常数。也可令一个单元为一其余为零，让不受控制的跳量出现在内边。带符号的通量项含梯度，在这样的分片常数上消失；真正给跳量正能量的是平方罚项。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 从 $K^+$ 向外读为
$$
\widehat j_{K^+,e}=-\tfrac12(\nabla u_h^++\nabla u_h^-)\cdot n_e
+\frac{\sigma}{h_e}(u_h^+-u_h^-).
$$
从 $K^-$ 向外，法向为 $-n_e$，高度差为 $u_h^--u_h^+$，整个式子恰取负号。亦可由两份单元指示函数的跳量分别为 $+1$ 与 $-1$ 立即得到。故公共边的两个通量积分在两个局部守恒式中严格抵消，不需要假设数值解的两侧梯度相等。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 记 $v(0)=a,v(h)=b$，斜率为 $(b-a)/h$，左、右外法向分别为 $-1,+1$。单元项为 $(b-a)^2/h$，两份相同边交叉项之和为 $-2(b-a)^2/h$，罚项为 $\sigma(a^2+b^2)/h$。故
$$
a_h(v,v)=\frac{\sigma(a^2+b^2)-(b-a)^2}{h}.
$$
由 $(b-a)^2\le2(a^2+b^2)$ 知 $\sigma>2$ 即正定。反过来沿 $b=-a\ne0$ 上述不等式取等：$\sigma=2$ 给零、$\sigma<2$ 给负值，所以准确门槛是严格大于 $2$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 用横线表示单元均值，取 $P_Ku(x)=\overline u+\overline{\nabla u}\cdot(x-\overline x)$。它的梯度和函数均值分别是 $\overline{\nabla u}$ 与 $\overline u$，所以误差的函数与梯度均值均为零。如果 $u$ 是仿射函数，梯度恒为 $\overline{\nabla u}$，且它在重心处取 $\overline u$，故公式还原原函数。令 $e=u-P_Ku$，按梯度各分量的均值零 Poincaré，$\|\nabla e\|_K\le Ch_K\|D^2e\|_K=Ch_K|u|_{H^2(K)}$。再对均值零的 $e$ 用一次 Poincaré，得 $\|e\|_K\le Ch_K\|\nabla e\|_K\le C'h_K^2|u|_{H^2(K)}$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 对顶点为原点，故 $b=(x,y)$；高 $\ell_e=1/\sqrt2$。沿斜边用 $y=1-x$、$ds=\sqrt2\,dx$，得 $\ell_e\int_e w^2=(1/\sqrt2)\int_0^1 x^2\sqrt2\,dx=1/3$。另一边因为 $\nabla w=(1,0)$，有 $w\,b\cdot\nabla w=x^2$，故右侧为 $4\int_0^1 x^2(1-x)\,dx=4(1/3-1/4)=1/3$。这里迹的长度因子与高互相配合，不能把边积分误读为只对横坐标积分。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 以单元中点为原点写局部坐标 $y\in[-h/2,h/2]$，$u$ 为一个仿射项减 $y^2$。因为 $y^2$ 与 $y$ 正交，要找最佳仿射逼近只需用常数 $\overline{y^2}=h^2/12$ 逼近这个二次项。误差平方为
$$
\int_{-h/2}^{h/2}(y^2-h^2/12)^2\,dy=h^5/180.
$$
共有 $1/h$ 个单元，故最小 $L^2$ 误差为 $h^2/\sqrt{180}$。破碎梯度误差则是以常数逼近局部导数；其变动项为 $-2y$，均值为零，最小平方误差 $4\int y^2\,dy=h^3/3$，全局范数为 $h/\sqrt3$。这些是不同单元可自由选择时的精确最小值，增加连续约束也不能做得更小。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 格式改变是
$$
a_h^{\rm ns}(w,v)-a_h(w,v)=2\sum_e\int_e\{\partial_n v\}[w].
$$
对原解 $w=u$，所有跳量（也包括齐次边界）都为零，所以原一致性不变。对对偶问题，原来由一致性和对称性得 $a_h(e,z)=a_h(z,e)=\int e^2$，故
$$
a_h^{\rm ns}(e,z)-\int_\Omega e^2
=2\sum_e\int_e\{\partial_n z\}[e].
$$
虽然 $[z]=0$，此处是 $[e]$ 而不是 $[z]$，一般不消失。因而无法把对偶平方范数直接换成新形式的一次正交测试，再顺利从 $z-P_hz$ 取到额外阶数；是否能用别的方法得到改进，需要另证。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 令 $\eta=u-P_hu$。每个 $K$ 由 (16.1)–(16.2) 给 $\|\eta_K\|_e^2\le C h_K^3 |u|_{H^2(K)}^2$、$\|\nabla\eta_K\|_e^2\le C h_K |u|_{H^2(K)}^2$。跳量平方和按 $(a-b)^2\le2(a^2+b^2)$ 归到两侧，乘 $h_e^{-1}\simeq h_K^{-1}$ 后每个单元贡献仍是 $C h_K^2 |u|_{H^2(K)}^2$。法向平均按平方凸性分到两侧，乘 $h_e\simeq h_K$ 后也有同一权重。边界按单侧处理，边数固定。形状规则只控制相邻单元与共同边的尺寸比例，不要求远处网格一样大。对偶证明保留两个逼近因子可得
$$
\|e\|_{L^2}^2\le C
\left(\sum_K h_K^2 |u|_{H^2(K)}^2\right)^{1/2}
\left(\sum_K h_K^2 |z|_{H^2(K)}^2\right)^{1/2}.
$$
若只知全局对偶正则性，第二因子可再由 $h C_{\rm reg}\|e\|_{L^2}$ 控制；保留原式则显式记录了两份解在不同单元上的正则性分布。

</div>
