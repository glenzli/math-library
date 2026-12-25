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

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**习题 17.1 解。** 按分量，$q=(u-1,u/2,(u+1)/4)^T$。守恒给 $(7u-3)/4=3$，所以
$$
u=\frac{15}7,\qquad
q=\left(\frac87,\frac{15}{14},\frac{11}{14}\right)^T .
$$
三个通量的和确为三。当三边的势都加二，$u$ 也加二会使 $u\mathbf1-\lambda$ 原样不变，所以 $q$ 与该格散度都不变；唯一性排除了其他改变。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**习题 17.2 解。** 取三边势 $\lambda=c\mathbf1$。当 $F=0$，局部式由 $q=0,\ u=c$ 满足。当 $F\ne0$ 时由 (17.2) 得 $u=c+F/\alpha,\ q=F R\mathbf1/\alpha$。其能量为
$$
q^T Mq=\frac{F^2}{\alpha^2}\mathbf1^T RMR\mathbf1
=\frac{F^2}{\alpha}.
$$
因此通量能量仅依赖源和局部材料，平移统一边势不影响它。单独将一个边的势改动则一般会改变通量。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**习题 17.3 解。** 令 $z=q+\delta$，其中 $\mathbf1^T\delta=0$。目标函数的增量是
$$
(Mq+\lambda)^T\delta+\tfrac12\delta^T M\delta
=\tfrac12\delta^T M\delta ,
$$
因为 $Mq+\lambda=u\mathbf1$。正定性给唯一极小点。对任意守恒向量 $z$，$-\lambda^Tz=q^TMz$；在 $M$ 内积下用 Cauchy–Schwarz 得 $(\lambda^T z)^2/(z^TMz)\le q^TMq=\lambda^TC\lambda$。若 $q\ne0$，取 $z=q$ 就达等号。若 $q=0$，局部式给 $\lambda$ 是常数，所有分子都为零；反过来常数 $\lambda$ 的确与每个守恒 $z$ 正交。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**习题 17.4 解。** 系数乘三时，$M$ 除三、$C$ 乘三；$R\mathbf1/\alpha$ 不变，因而两格的各项基础源分别为 $2/3$、$1/3$。记共享斜边势为 $\lambda$，外向合量为
$$
(2/3-4\lambda)+(1/3-12\lambda)=1-16\lambda .
$$
令它为零得 $\lambda=1/16$；斜边向外量分别是 $5/12$ 和 $-5/12$。第一格两条外缘各流出 $2/3+2/16=19/24$，第二格各流出 $1/3+6/16=17/24$。于是每格总外向量依次是 $5/12+2(19/24)=2$ 与 $-5/12+2(17/24)=1$，正好等于各自源。内部边的合量单独为零。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**习题 17.5 解。** 三个单位边中点值对应的仿射基是 $-1+2x_1+2x_2$、$1-2x_1$、$1-2x_2$，梯度依次为 $(2,2),(-2,0),(0,-2)$。源为零时局部能量等于 $|K|\nabla w_K^T\mathsf A\nabla w_K$，$|K|=1/2$，所以
$$
C=\begin{pmatrix}
2(a+b)&-2a&-2b\\
-2a&2a&0\\
-2b&0&2b
\end{pmatrix}.
$$
例如第一与第二梯度的 $\mathsf A$ 内积是 $-4a$，再乘面积得到 $-2a$。三行的和仍为零，且改变 $a$ 只直接改沿第一坐标梯度记账的板块；无需先装配或反演 $M$ 就可验证。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 不能。第一分支需净流出二而它当前为零；第二分支需净流出负二而它也为零。两个分支没有公共边可以互相抵消这种不相容，合并整个网格的一个总和只是较弱的必要条件。分别把边界外向总量给为 $2,-2$ 就相容，例如在每个分支任选一条外边各承担该分支的全部指定总量，其他边为零。负号表示第二分支净流入二。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 钉住一条边会排除这个连通分支唯一的常数零方向；其余边的主子矩阵正定，故删行后的方程可解且唯一。恢复为全边势后，用原方程右端减去 $L\lambda$ 得残差。由于右端各分量和为零，且 $\mathbf1^T L=0$，残差总和也为零。保留各行残差都为零，所以删去的那一行也必为零。设回填后的格平均势的体积平均为
$$
\bar u=\frac{\sum_K|K|u_K}{\sum_K|K|}.
$$
在所有边势和格势上共同减 $\bar u$，通量及原始方程都不变。新的规范下被钉住的边一般不再是零，但体积平均已经为零，两者都是可用的不同基准。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 两格共用的斜边对应同一内部边。由例 17.3 得 $L_{JJ}=8$、$L_{JB}=-2\mathbf1^T$、$L_{BB}=2I_4$，这里 $\mathbf1\in\mathbb R^4$。因此
$$
S_B=2I_4-\tfrac12\mathbf1\mathbf1^T.
$$
当 $\lambda_B=(1,0,0,0)^T$，$q_B=-S_B\lambda_B=(-3/2,1/2,1/2,1/2)^T$。它的总和为零，无源守恒；但单条边都有非零交换。内边势为 $-L_{JJ}^{-1}L_{JB}\lambda_B=1/4$，用局部式可独立恢复这四个外向量。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 源向量逐格在三边平均分配。共有内边的 $r_J=2/3-1/3=1/3$；外四边的 $r_B=(2/3,2/3,-1/3,-1/3)^T$。外缘势为零，故
$$
\lambda_J=1/24,\qquad
\widetilde r_B=r_B+2(1/24)\mathbf1=(3/4,3/4,-1/4,-1/4)^T .
$$
这就是外向量，总和是一，等于 $F_1+F_2$ 而不是零。斜边两侧量分别是 $2/3-4/24=1/2$ 和 $-1/3-4/24=-1/2$，内边仍然精确相消。外边是给势的，不应另要求零通量。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 记 $d=v_J-v_J^*$。零源意味着最优值满足 $L_{JJ} v_J^*+L_{JB}\lambda_B=0$。在能量中用 $v_J=v_J^*+d$ 展开，交叉项因这条式子消失，超额正好是 $d^T L_{JJ}d$。近似回填的内部边外向合量为 $m_J=-(L_{JJ}v_J+L_{JB}\lambda_B)=-L_{JJ}d$，所以
$$
\text{能量超额}=m_J^TL_{JJ}^{-1}m_J .
$$
这里用的是由同一批单元回填得到的合量，不是仅量格内散度。每个格都守恒并不保证公共边不漏量；这条恒等式正好测量后一种不相容。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 边 $F$ 的相邻单元记为 $K$。梯度 $g_K$ 为常向量，所以
$$
 h_F\|\partial_n v_h\|_F^2=|F|^2|n\cdot g_K|^2
 \le (|F|^2/|K|)\|\nabla v_h\|_K^2 .
$$
每个三角形至多贡献三条边，因而得到题述常数。整体缩放时分子 $|F|^2$ 和分母 $|K|$ 都按长度二次方变，比例不改变。形状正则进一步使各单元不因退化成针状而使这个比例无界。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** 在长度 $h$ 的仿射元上，梯度为 $(b-a)/h$；两端外法导数分别是 $-(b-a)/h$、$(b-a)/h$。体积能量是 $(b-a)^2/h$，两个通量项各减去 $(b-a)^2/h$，再加上两端罚量，故
$$
 A=\frac1h\begin{pmatrix}\gamma-1&1\\1&\gamma-1\end{pmatrix}.
$$
向量 $(1,1)$ 的特征值为 $\gamma/h$；$(1,-1)$ 的为 $(\gamma-2)/h$。因此 $\gamma>2$ 才正定，$\gamma=2$ 的零向量方向是奇端点值 $(1,-1)$，而不是常数。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 仿射函数 $u$ 本来就在 $V_h$，且外法导数是 $bn_x+cn_y$。由于 $\Delta u=0$，逐格积分分部后内边通量抵消，$\int_\Omega\nabla u\cdot\nabla v_h=\sum_F\langle\partial_nu,v_h\rangle_F$。它抵消 (19.1) 的第一通量项；第二个通量及罚项再用 $u=g$，恰成为边界右侧。故 $u$ 满足离散方程，强制性给唯一性，所以 $u_h=u$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** 被删的左侧精确项是 $-\langle\partial_n v_h,u\rangle$，由于 $u=g$，原本等于同时被删的右侧项，故原一致性保留。记修改的型为 $a_h^-$。对零边迹的对偶解 $z$，所有含 $z|_\Gamma$ 的项消失，得到
$$
 a_h^-(e,z)=(\nabla e,\nabla z)
           =(e,e)+\sum_F\langle\partial_n z,e\rangle_F.
$$
最后一项就是未被对称项抵消的边界误差。不能不作额外估计就重复原先的二阶 $L^2$ 误差推导。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** 对任意 $w_h$ 令 $\xi_h=u_h-w_h$。正交性给
$$
 c_D\|\xi_h\|_D^2
 \le a_h(\xi_h,\xi_h)=a_h(u-w_h,\xi_h)
 \le C_a C_{\rm tr}'\|u-w_h\|_*\|\xi_h\|_D .
$$
若 $\xi_h\ne0$，约掉一次范数再用范数比较，得 $\|\xi_h\|_*\le C_a(C_{\rm tr}')^2\|u-w_h\|_*/c_D$；$\xi_h=0$ 时也真。最后三角不等式给 $1+C_a(C_{\rm tr}')^2/c_D$ 作为可用系数。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 先展开单边分子：
$$
 \langle w,v\rangle-d_F\langle w,\partial_n v\rangle
 +\epsilon\langle\partial_n w,v\rangle
 -\epsilon d_F\langle\partial_n w,\partial_n v\rangle
 -\langle g_\epsilon,v-d_F\partial_n v\rangle.
$$
再把第一分部积分的 $-\langle\partial_n w,v\rangle$ 合入，$\partial_nw$ 和 $v$ 的总系数变为 $\epsilon/(\epsilon+d_F)-1=-d_F/(\epsilon+d_F)$，与对称的另一项相同。已知项移至右侧即得所列负载。若删去负通量平方项，精确 $u$ 配任意试探 $v$ 的左减右增量为 $\sum_F\epsilon d_F\langle\partial_nu,\partial_n v\rangle_F/(\epsilon+d_F)$，通常不为零。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** 对端点值 $(a,b)$，记 $\sigma=(b-a)/h$。有体积能量 $h\sigma^2$，两端法导数为 $-\sigma,\sigma$，故
$$
 a_{\epsilon,h}(v,v)
 =h\sigma^2+\frac{(a^2+b^2)-2dh\sigma^2-2\epsilon d\sigma^2}{\epsilon+d}.
$$
代入 $(1,1)$、$(1,-1)$ 并除各自的欧氏范数平方二，得到特征值
$$
 \lambda_e=(\epsilon+d)^{-1},\qquad
 \lambda_o=(1-2/\gamma)\frac{1+2\epsilon/h}{\epsilon+d}.
$$
两方向交叉项为零（也可直接乘组装矩阵），有限 $\epsilon$ 时正定的条件仍是 $\gamma>2$。极限分别为 $0$ 与 $2(1-2/\gamma)/h$：常数失去控制，非平凡斜率仍有严格正能量。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 在 (20.5) 以常数一作试探，左侧为零，右侧为 $\int_\Omega f+\int_\Gamma g_N$，故总量相容必要。反之若相容，负载消灭所有常数，能下放到 $V_h/\mathbb R$。由逆迹估计，
$$
 a_{\infty,h}(v_h,v_h)\ge(1-C_{\mathrm{tr}}/\gamma)\|\nabla v_h\|_2^2 .
$$
$\gamma>C_{\mathrm{tr}}$ 时，右侧只在常值方向为零，在商空间上正定。有限维线性问题因而有唯一商解，提升回 $V_h$ 有任意加法常数；负项没有新增核。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 仿射 $u$ 的 Laplace 算子为零，积分分部给 $\int_\Omega \nabla u\cdot\nabla v-\sum_F\langle\partial_n u,v\rangle_F=0$。由 $g_D=u|_\Gamma$、$g_N=\partial_nu$，第二残差 $u+\epsilon\partial_nu-g_D-\epsilon g_N$ 也消失。对每个有限 $\epsilon$，$u$ 是离散空间成员又满足方程，故由强制性得 $u_h=u$。在纯通量极限，只有 $\partial_nu$ 是数据，仅能得到 $u_h-u$ 为常数；若再按同一规则固定平均，便选择它们的同一代表。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 常数测试得到的是
$$
 \sum_F\frac{\int_F[u_h-g_D-d_F(\partial_nu_h-g_N)]}{\epsilon+d_F}
  =F_*,
$$
因为左侧型还保留了与 $\partial_nu_h$ 有关的那一个通量项。设 $\tau=1/\epsilon$、$C_\tau=\tau c_\epsilon$，记 $Z=\{z_h\in V_h:\int_\Omega z_h=0\}$。在固定网格上，原离散矩阵各系数关于 $\tau$ 在零点解析。把试探空间分成常数一与 $Z$：常数试探下，$C_\tau$ 的系数趋于 $|\Gamma|$，$z_\epsilon$ 的系数趋零；对 $v\in Z$，$C_\tau$ 的系数趋于 $\sum_F\int_F(v-d_F\partial_nv)$，$z_\epsilon$ 的型是 (20.5) 的极限型。极限系统因此是一个首块 $|\Gamma|$、第二对角块为 $a_{\infty,h}|_Z$ 的下三角块系统。两块可逆，故缩放后的两项有解析极限，$C_\tau=F_*/|\Gamma|+O(\tau)$ 且 $z_\epsilon=O(1)$。若 $F_*\ne0$，这给题述常数发散。若 $F_*=0$，则 $C_\tau$ 的零阶项为零，所以 $c_\epsilon$ 也有有限极限。将加权恒等式乘 $\epsilon$ 后取极限，得到 $\sum_F\int_F[u_\infty-g_D-d_F(\partial_nu_\infty-g_N)]=0$，它固定了 Neumann 解的常数代表。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1** 在整个扇形上先定义单位尺度的模板 $u_1=\chi_1w$、$f_1=-\Delta u_1$，二者都支撑在半径 $2$ 以内。由 $w$ 的齐次性，
$$
 u_R(x)=R^\alpha u_1(x/R),\qquad
 \nabla u_R(x)=R^{\alpha-1}(\nabla u_1)(x/R),\qquad
 f_R(x)=R^{\alpha-2}f_1(x/R).
$$
在二维换元 $x=Ry$ 时面积乘 $R^2$，只要整个支撑装进正确的局部扇形，故 $|u_R|_1=R^\alpha|u_1|_1$、$\|f_R\|_2=R^{\alpha-1}\|f_1\|_2$；右边范数在模板扇形上取。这里第一道导数和第二道导数分别造成一个与两个 $R^{-1}$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2** 写 $\overline G=|K|^{-1}\int_K G$。因为 $\int_K(G-\overline G)=0$，
$$
 \int_K|G-g|^2=\int_K|G-\overline G|^2+|K|\,|\overline G-g|^2,
$$
故唯一的最优常向量为 $\overline G$。对角尖处的梯度，$\nabla u(hy)=h^{\alpha-1}\nabla w(y)$，故 $g_h=h^{\alpha-1}|K_*|^{-1}\int_{K_*}\nabla w$。取得的最小平方误差为 $h^{2\alpha}$ 乘以参考三角形上 $\nabla w$ 到其平均的平方距离；最小范数则正比于 $h^\alpha$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3** 角度 $3\pi/2$ 给出 $\alpha=2/3$。每个单位方块有 $m^2$ 小正方形，每个再分为两个三角形，故 $N_h=6m^2$。所有单元直径均为 $h=\sqrt2/m$，且原点附近有随 $1/m$ 缩放的固定形状三角形，因而可用 (21.3)–(21.4)。能量误差与 $m^{-2/3}$ 同阶，也就是与 $N_h^{-1/3}$ 同阶。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4** 以 $e=u_h-u$ 记误差。展开 $J(u+e)$，得到
$$
 J(u_h)-J(u)=\tfrac12|e|_1^2+
         \int_\Omega\nabla u\cdot\nabla e-\int_\Omega fe.
$$
最后两项由弱方程相消，因为 $e\in H_0^1(\Omega)$。于是在满足相似角单元条件的准一致网格上，$J(u_h)-J(u)\asymp h^{2\alpha}$。这并非 $L^2$ 误差的结论，只是该能量泛函在极小点附近的二次差值。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5** $g''(z)=\alpha(\alpha-1)r^{\alpha-2}e^{i(\alpha-2)\theta}$。当 $\theta\downarrow0$，它趋于实数 $\alpha(\alpha-1)r^{\alpha-2}$，由引理 21.1 的 Hessian 表示可知
$$
 D^2u\longrightarrow \alpha(\alpha-1)r^{\alpha-2}
               \begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
第一条边上径向单位向量趋于 $(1,0)$，其径向二次型极限为零，但两个混合导数并不为零。完整 Hessian 对任意方向的向量都保持同一长度倍率，不能只观察某个方向上的二次型就断定没有曲率。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1** 当 $\mu=1>\alpha$，定理 22.3 给 $h^{2/3}\asymp N_h^{-1/3}$。若 $\mu=2/3$，等于临界值，得到 $h\sqrt{\log(1/h)}\asymp N_h^{-1/2}\sqrt{\log N_h}$。若 $\mu=1/2<2/3$，得到 $h\asymp N_h^{-1/2}$。最后一种取得这里线性元的无对数一阶；刚好临界的尺寸会让每圈误差积累成对数。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2** 在最内层用直径与离角距离同阶的分界，自洽条件为 $\delta\asymp h\delta^\sigma$，故 $\delta\asymp h^{1/(1-\sigma)}$。对应 $\mu=1-\sigma$。无对数的一阶要求 $\mu<\alpha$，即 $\sigma>1-\alpha$；另外题设 $\sigma<1$ 保证 $\mu>0$。在 $\sigma=1-\alpha$ 只有临界的对数修正。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3** 重心 $z_K=(s/3,s/3)$，最优常向量为 $b+Hz_K$。因为 $|Hv|^2=\gamma^2|v|^2$，
$$
 \inf_g\|G-g\|_{L^2(K)}^2
   =\gamma^2\frac{(s^2/2)(s^2+s^2+2s^2)}{36}
   =\frac{\gamma^2s^4}{18}.
$$
故最小范数为 $|\gamma|s^2/\sqrt{18}$。这里 $h_K=\sqrt2s, |K|^{1/2}=s/\sqrt2$，乘积正好是 $s^2$。在角点问题中 $|\gamma|$ 的量级由 Hessian 提供，是 $r_K^{\alpha-2}$；这便是 (22.4) 的三个因子。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4** 在局部扇形内，用面积元 $\rho\,d\rho\,d\theta$，有
$$
 M_h(r)=\omega h^{-2}\int_r^{2r}\rho^{2\mu-1}\,d\rho
       =\frac{\omega(2^{2\mu}-1)}{2\mu}\,h^{-2}r^{2\mu}.
$$
故 $M_h(2r)/M_h(r)=2^{2\mu}$。向内半径减半时，这项计数只剩 $2^{-2\mu}$ 倍：即使单个三角形更小，环带面积也缩得更快。这里是连续计数的精确比例，不要求真实网格有某一整圈刚好由完整三角形构成。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5** $\omega=5\pi/3$ 对应 $\alpha=3/5$。对 $\mu=1$，误差与 $N_h^{-3/10}$ 同阶，因此达到 $\varepsilon$ 精度所需的单元数为 $\varepsilon^{-10/3}$ 的量级。对 $\mu=1/2<3/5$，误差与 $N_h^{-1/2}$ 同阶，所以只需 $\varepsilon^{-2}$ 的量级。两边都是由上下误差界得到的量级，不是一次试网格得到的经验数字。

</div>

## 第二十三章

[返回本章](23_overlapping_schwarz_energy_and_strip_modes.md)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 正交直和中，$e=e_1+e_2$ 且 $P_1e=e_1$、$P_2e_2=e_2$。逐步扣除后误差为零。此时 (23.1) 可取 $C_s=1$，但 (23.2) 只保证误差平方最多留 $2/3$；证明用了适合非正交情形的统一上界，没有在这组正交分量上重新取最优常数。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 只有 $B=(\beta,\alpha)\times(0,H)$ 中有非零的 $\nabla\chi_i$。保持该处的积分，就有
$$
       \sum_i\|\nabla(\chi_i v)\|_2^2
              \le 2\|\nabla v\|_2^2+4\delta^{-2}\|v\|_{L^2(B)}^2 .
$$
若 $v$ 在重叠带内很小，第二项就远低于用全域 Poincaré 得到的统一项。特别地，带内为零时只剩第一项；不能因为某一个误差有此性质就断言所有误差共享更小的常数。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 两个比值相同，均为 $\sinh(\mu_k)/\sinh(2\mu_k)=1/(2\cosh\mu_k)$，所以
$$
                      r_k=\frac1{4\cosh^2(\mu_k)}
                                \sim e^{-2\mu_k}\qquad(k\to\infty).
$$
这个常数正对应每轮跨两次宽度为一的重叠。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 高度方向常数意味着左块振幅是一条从 $0$ 到 $g$ 的直线，在 $x=\beta$ 取 $g\beta/\alpha$。同样，右块振幅从 $x=\beta$ 的这个值线性降到 $x=L$ 的零值，在 $x=\alpha$ 再乘 $(L-\alpha)/(L-\beta)$。因此
$$
                  r_0=\frac{\beta}{\alpha}\frac{L-\alpha}{L-\beta} .
$$
它正是 (23.3) 中以 $\sinh(\mu s)\sim\mu s$ 取出的极限。水平外边界仍保留左右的 Dirichlet 锚定，所以这一常数模态并不是整个区域的未锚定常数。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** $\beta\uparrow\alpha$ 时两个分子分别趋于各自分母，故固定 $k$ 的 $r_k\to1$。没有物理重叠，两次 Dirichlet 交换只是在同一条线上反复抄同一个迹，不会衰减它。若固定 $\delta>0$ 后细化网格，连续计算的 $r_k$ 和离散分解所保护的物理重叠都没有消失；不能只看重叠层数而忘了它的长度。

</div>

## 第二十四章

[返回本章](24_robin_transmission_and_optimized_schwarz.md)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 用 $\coth z=z^{-1}+z/3+O(z^3)$ 及指数形式，得
$$
 d(\mu)=1/s+(s/3)\mu^2+O(\mu^4)\quad(\mu\downarrow0),\qquad
 d(\mu)=\mu[1+2e^{-2\mu s}+O(e^{-4\mu s})]\quad(\mu\to\infty).
$$
零频时调和振幅为从外侧的零值线性变到界面值 $g$，外法向导数为 $g/s$，直接读出 $d(0)=1/s$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** (24.4) 给 $p_*=\sqrt{1\cdot9}=3$，因子为 $(3-1)/(3+1)=1/2$。$2^{-9}=1/512$ 大于阈值，而 $2^{-10}=1/1024<1/1000$，所以最坏情况下须十轮。取端点 $d=1$ 或 $9$ 的纯模态即可实现这个最坏因子。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 两侧在对称模型中都读到同一个 $d$。若不翻法向，方程变成 $(p+d)g_1^{\,m+1}=(p+d)g_2^{\,m}$，另一条同样，所以迭代矩阵是
$$
                     \begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
每轮交换两侧，不衰减。两个外法向相反，发送块按自己的外法向量出的导数必须取反，才是接收端外法向方向的导数。一个全局光滑解的两侧外法向导数之和为零，这给出简单的实现检验。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 当 $p=d_2$，(24.2) 的右上项为零，所以第一轮左迹为零；下一轮右迹也从这个零迹读到零，且左迹仍为零。亦即 $M$ 严格下三角且 $M^2=0$。若让左块的接收参数为 $p_1=d_2$、右块的为 $p_2=d_1$，两条发送系数同时为零，因而一轮消掉。要对多个频率同时这么做，传输参数就必须能随频率改变。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** $p_*=\sqrt{d_- c/h}$，而
$$
       1-\rho_*=\frac2{\sqrt{c/(h d_-)}+1}
                =2\sqrt{d_-/c}\sqrt h+O(h).
$$
对于固定 $p$，在 $d_+>p$ 后，高频端
$$
       1-|q(d_+,p)|=\frac{2p}{p+c/h}
                        =\frac{2p}{c}h+O(h^2).
$$
所以当高端持续增大，固定参数的收缩裕量是 $h$ 阶，优化参数给出 $\sqrt h$ 阶。两者都会失去固定正裕量，但后者失去得更慢。

</div>

## 第二十五章

[返回本章](25_conforming_eigenvalue_minmax_and_ritz_error.md)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 唯一帽函数 $\phi$ 在左半区间为 $2x$，右半区间为 $2(1-x)$。故
$$
 m=\int_0^1\phi^2=2\int_0^{1/2}4x^2\,dx=\frac13,\qquad
 a=\int_0^1|\phi'|^2=4.
$$
离散空间仅一维，特征值为 Rayleigh 商 $a/m=12$。连续首特征函数是 $\sin(\pi x)$ 的归一化倍数，首特征值为 $\pi^2<12$，符合保形空间给出特征值上界的性质。若问题讨论的是弦的角频率而不是其平方，则离散首角频率为 $\sqrt{12}$，真实首角频率为 $\pi$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 记两个空间的离散特征值为 $\lambda_{k,1}$、$\lambda_{k,2}$。由定理 25.2 对共同编号，分别有
$$
 \lambda_1\le\lambda_{1,2}\le\lambda_{1,1},
 \qquad
 \lambda_3\le\lambda_{3,2}\le\lambda_{3,1}.
$$
对于第四个编号，第二个空间有四维子空间，因此 $\lambda_4\le\lambda_{4,2}$。而 $V_1$ 的维数为三，只有三个矩阵特征值（按重数计），没有四维候选子空间。于是无法给出一个有限的 $\lambda_{4,1}$，也不能在缺少定义的情况下比较它与 $\lambda_{4,2}$。要近似某一个编号，离散空间至少须有该编号所需的维数。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 参数为 $2\eta_h^2/\lambda_1=2(0.2)^2/4=0.02=1/50$，小于一，符合定理前提。因此
$$
 25\le\lambda_{k,h}\le\frac{25}{1-1/50}
 =\frac{1250}{49},
$$
相应误差界为
$$
 0\le\lambda_{k,h}-25\le\frac{25}{49}\approx0.5102.
$$
这个保形误差上界使用的是整个前 $k$ 维模态空间的最坏能量投影误差；仅拿某一个模态的插值误差代入而不验明其他模态，一般不够。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 由于两个归一化特征函数 $L^2$ 正交，$v$ 也满足 $\|v\|_0=1$；它们的能量内积亦为零。于是
$$
 \mathcal R(v)
 =\lambda_1\cos^2\theta+\lambda_2\sin^2\theta
 =\lambda_1+(\lambda_2-\lambda_1)\sin^2\theta .
$$
第一模态之外的平方质量为 $1-|(v,u_1)_0|^2=1-\cos^2\theta=\sin^2\theta$，恰等于 $(\mathcal R(v)-\lambda_1)/(\lambda_2-\lambda_1)$（假设首谱间隙严格为正）。因此当间隙非常小时，即使 $\sin^2\theta$ 较大，Rayleigh 商也可能与 $\lambda_1$ 很接近；仅从一个很小的特征值误差无法据此断言振型接近某个特定的首模态。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 分解 $u-v_h=(u-\Pi_hu)+(\Pi_hu-v_h)$，后项属于 $V_h$，由能量正交性知两项正交，所以平方范数恰相加。尤其 $\|u-\Pi_hu\|_a\le\|u-v_h\|_a$。对单位质量向量 $u=\sum_{j=1}^kc_j u_j$，有 $\sum_j|c_j|^2=1$。应用投影的线性性与该最佳逼近不等式，
$$
 \|u-\Pi_hu\|_a
 \le\sum_{j=1}^k|c_j|\|u_j-\Pi_hu_j\|_a
 \le Ch^p\sum_j|c_j|\le C\sqrt{k}\,h^p.
$$
故 $\eta_h\le C\sqrt{k}\,h^p$。固定 $k$ 且 $p>0$ 时，当 $h$ 足够小时满足 $2\eta_h^2<\lambda_1$，定理 25.3 得 $\lambda_{k,h}-\lambda_k=O(h^{2p})$。这个推导明确核对了对整个子空间的一致上界，而不是仅依赖各个近似函数的个别收敛性。

</div>

## 第二十六章

[返回本章](26_mass_lumping_and_uniform_string_spectrum.md)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 线性函数在单元上的两个顶点值为一和三。用一维精确局部质量矩阵，得
$$
 m_T(v,v)=\frac h6(2+2\cdot1\cdot3+2\cdot9)=\frac{13h}{3},
 \qquad m_{L,T}(v,v)=\frac h2(1+9)=5h.
$$
二者之差为 $2h/3$。梯度为常数 $(3-1)/h=2/h$，因此能量 $a_T(v,v)=4/h$。用质量差恒等式 $h^2a_T(v,v)/6=(h^2/6)(4/h)=2h/3$，恰好与直接计算一致。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 对二维单纯形，局部矩阵为 $M_T=|T|(I+\mathbf1\mathbf1^T)/12$、$M_{L,T}=|T|I/3$。取向量 $v=(1,-1,0)^T$，有 $\mathbf1^T v=0$、$\|v\|_2^2=2$，所以
$$
 m_T(v,v)=|T|/6,\qquad m_{L,T}(v,v)=2|T|/3=4m_T(v,v).
$$
当 $v=\mathbf1$，平方范数为三且元素之和为三，得到 $m_T(v,v)=|T|(3+9)/12=|T|$、$m_{L,T}(v,v)=|T|$。因此一般二维单纯形的最坏比例确实可以达到四（对于任一非零均值为零的顶点向量都能取到），这一局部普适因子不能再降低。如果额外对局部向量施加结构限制，则可能有不同的上界，但那不是同一命题。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 在一维有 $\alpha=1/6$。所以集中质量特征值满足
$$
 \frac{100}{1+(1/6)(0.1)^2\,100}
 =\frac{600}{7}\le\lambda_{k,L,h}\le100.
$$
另一个仅依赖维数的下界为 $100/(1+2)=100/3$，显著弱于 $600/7\approx85.71$。这里比较的两者都是离散特征值，不能只由这个数字区间断言集中质量的结果小于某一个尚不知道的真实连续特征值。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 此时 $h=1/4$、$\theta_2=2\pi/4=\pi/2$，第二个向量的三个内点分量为
$$
 x^{(2)}=(\sin(\pi/2),\sin(\pi),\sin(3\pi/2))^T=(1,0,-1)^T .
$$
用命题 26.3 得
$$
 \lambda_{2,h}=\frac{6}{(1/16)\cdot2}=48,\qquad
 \lambda_{2,L,h}=\frac{2}{1/16}=32.
$$
真实特征值是 $(2\pi)^2=4\pi^2\approx39.48$，故 $32<4\pi^2<48$。在该模态上两种离散方法使用同一个振型向量，却因为分母的质量型不同而给出不同的频率平方。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 固定首编号，真实值 $\lambda_1=\pi^2$ 为常数。命题 26.4 中两种特征值的主误差分别为 $\pi^4h^2/12$ 和 $-\pi^4h^2/12$，绝对值同阶且主系数相等。步长减半后两者误差绝对值与原值之比均趋于 $1/4$（即缩小四倍）。算术平均的主误差为 $\pi^6 h^4/360$，步长减半后比值趋于 $1/16$（缩小十六倍）。若只问角频率而非频率平方，由平方根在正的 $\lambda_1$ 处可微，展开仍得到相同的阶数比值，但误差系数不同。

若每次改用最高可用编号 $k=N-1$，则 $\lambda_k$ 随 $N$ 增长，且 $\theta_k=(N-1)\pi/N$ 趋于 $\pi$ 而非零，余弦的小角展开不能据此给出一致的二阶、四阶收敛比值。要讨论这类最高频误差，需回到命题 26.3 的精确离散谱公式。

</div>

## 第二十七章

[返回本章](27_projection_constants_and_certified_eigenvalue_lower_bounds.md)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 两个单元长度均为 $1/2$，所以 $C_h=1/(2\pi)$。代入定理 27.1，
$$
 \frac{12}{1+12/(4\pi^2)}
 =\frac{12\pi^2}{\pi^2+3}\le\lambda_1\le12 .
$$
区间宽度为 $12-12\pi^2/(\pi^2+3)=36/(\pi^2+3)$。因为 $\pi^2>9$，下界 $12\pi^2/(\pi^2+3)$ 小于 $\pi^2$；同时 $\pi^2<12$，所以连续首特征值确实位于这条夹逼中。这一证书不需要在构建有限元解时就把精确首特征值作为常数输入；精确值仅用于比较。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 最长单元为 $[1/4,3/4]$，长度 $1/2$，故最优常数仍是 $1/(2\pi)$。取
$$
 e(x)=
 \begin{cases}
 \sin(2\pi(x-1/4)),&1/4\le x\le3/4,\\
 0,&\text{其他}.
 \end{cases}
$$
该函数连续、属于 $H_0^1(0,1)$，在全部节点为零，所以能量投影为零。它在最长单元的 Dirichlet 首模态正好实现区间 Poincaré 等号，质量与能量范数之比为 $1/(2\pi)$。细分第一个单元以后最长单元不变，并且这个函数仍在新节点处取零，故最优投影常数不变。若只希望降低这一全局最坏情况常数，必须处理当前最长单元。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** 本定理给的区间宽度为 $\Lambda-\Lambda/(1+C_h^2\Lambda)$，相对于上界的比例为
$$
 1-\frac1{1+C_h^2\Lambda}
 =\frac{C_h^2\Lambda}{1+C_h^2\Lambda}.
$$
记 $x=C_h^2\Lambda\ge0$，则要求 $x/(1+x)\le1/100$。由于分母为正，等价于 $100x\le1+x$，故充要条件为
$$
 C_h^2\Lambda\le\frac1{99}.
$$
这是该证书达到相对宽度目标的充要条件；实际误差可能比证书宽度小，所以它不是实际误差小于 $1\%$ 的必要条件。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** 在 $V_h=\operatorname{span}(u_1,\ldots,u_N)$ 时，能量投影消去后留下的误差只能由第 $N+1$ 号及以后模态组成。因此
$$
 \|e\|_0^2=\sum_{j>N}|c_j|^2
 \le\frac1{\lambda_{N+1}}\sum_{j>N}\lambda_j|c_j|^2
 =\frac{\|e\|_a^2}{\lambda_{N+1}}.
$$
取 $e=u_{N+1}$ 可取等，所以最优常数恰为 $\lambda_{N+1}^{-1/2}$。再从 Poisson 解算子看，对单位质量源项 $f$，能量投影误差为
$$
 \|Tf-T_hf\|_a^2
 =\sum_{j>N}\frac{|(f,u_j)_0|^2}{\lambda_j}
 \le\lambda_{N+1}^{-1}.
$$
取 $f=u_{N+1}$ 同样取等。因此两种定义得到相同的最优常数。这正是命题 27.4 在精确谱子空间上的特例。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 写严格包围的离散特征值为 $\Lambda\in[99,101]$，且 $C_h^2\le10^{-4}$。函数 $F(t)=t/(1+10^{-4}t)$ 对正数严格递增，而用更大的投影常数只会降低证书的下界。于是
$$
 \lambda_k\ge\frac{\Lambda}{1+C_h^2\Lambda}
 \ge\frac{\Lambda}{1+10^{-4}\Lambda}
 \ge\frac{99}{1+99/10000}
 =\frac{990000}{10099}.
$$
上界则由 $\lambda_k\le\Lambda\le101$ 得到。故严格区间为 $[990000/10099,101]$。在下界证书中要控制其最小可能值，所以代入已验证的离散下端点 $99$；代入 $101$ 会使表达式增加，除非另有证据证明实际 $\Lambda$ 也达到了这一值，否则无法从现有数据保证这个更大的下界。

</div>

## 第二十八章

[返回本章](28_equilibrated_eigen_residuals_and_gap_enclosures.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1** 归一化组合的两个平方质量系数都是 $1/2$，故 $\mu=(2+5)/2=7/2$，而 $\lambda_1-\mu=-3/2$、$\lambda_2-\mu=3/2$。命题 28.1 第一式给
$$
 \delta^2=\frac12\left(\frac{(3/2)^2}{2}+
                         \frac{(3/2)^2}{5}\right)=\frac{63}{80}.
$$
第二式中的加权倒谱和为 $b=(1/2)(1/2+1/5)=7/20$，故
$$
 \mu^2 b-\mu=\frac{49}{4}\frac7{20}-\frac72=\frac{63}{80}.
$$
两条表达式一致。这一误差是相对于连续的能量对偶范数，而非普通 $L^2$ 算子残差范数。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2** 因为 $u_3$ 是精确特征函数，$\mu=\lambda_3$ 且 $a(u_3,v)-\lambda_3(u_3,v)_0=0$ 对全部 $v\in V$ 成立，因此 $\delta=0$。选 $\rho=0$，便有 $\epsilon=0$，定理 28.3 得到单点区间 $[\lambda_3,\lambda_3]$。这确实包含一个真实特征值，但假设 $\lambda_3>\lambda_1$ 正说明它不是首特征值区间。对任意具体模态作残差检查，若没有独立的编号信息，只能说明该模态在谱中接近某个位置，不能仅凭残差大小识别位置。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3** 已知 $\mu=7/2$、$\rho^2=63/80$、$\beta=5$，于是
$$
 \frac{\beta\rho^2}{\mu(\beta-\mu)}
 =\frac{5(63/80)}{(7/2)(3/2)}=\frac34 .
$$
下界为 $(7/2)/(1+3/4)=2$，恰是首特征值。更一般地，若试探函数只由第一、第二特征值对应的模态组成，则定理 28.4 证明中非零系数只对应 $\lambda_1$ 和 $\lambda_2$。当 $\beta=\lambda_2$ 时，两个谱项各自都满足
$$
 \frac{(\lambda_j-\lambda_1)(\lambda_j-\beta)}{\lambda_j}=0.
$$
所以求和后原本的非负性关系取等。若 $\mu<\beta$ 且 $\rho=\delta$，定理证明中除以正分母的步骤不会产生额外不等式，所以下界精确等于 $\lambda_1$。这说明仅凭 $\mu,\delta$ 和精确第二谱界所能给出的这条下界，在该类别上已经是锐的。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4** 由命题 28.2，残差范数上界为
$$
 \rho=0.2+\frac13\cdot0.3=0.3 .
$$
由于 $\mu=10<\beta=30$，定理 28.4 适用，所以
$$
 \lambda_1\ge\frac{10}{1+30(0.3)^2/(10(30-10))}
 =\frac{20000}{2027},
 \qquad \lambda_1\le10.
$$
若错误丢弃散度误差项，就没有足够理由断言真实连续残差范数不大于 $0.2$。将这个尚未验证的小数进一步代入首谱公式，会得到一个增大的下界，但它没有从题设得到严格支持。正确的通量界须同时核实梯度匹配与散度平衡。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5** 在左半区间上 $q'(x)=-24\sqrt3\,x$，恰等于 $-12w(x)$。由右半区间的反射定义，
$$
 q'(x)=q'(1-x)=-24\sqrt3(1-x)=-12w(x).
$$
$1/2$ 处左右的通量值均为零，故 $q$ 具有全局弱导数，且散度平衡确实成立。因为 $w(0)=w(1)=0$，有 $\int_0^1w'=0$；通量关于中点反对称，亦有 $\int_0^1q=0$。于是定义
$$
 v(x)=\int_0^x (w'(t)-q(t))\,dt,
$$
便得 $v(0)=v(1)=0$，且 $v\in H_0^1(0,1)$、$v'=w'-q$。由平衡残差表示，$r(v)=\int_0^1(w'-q)v'=\|v'\|_2^2$，所以 $\delta\ge r(v)/\|v'\|_2=\|w'-q\|_2$（此处 $v$ 非零）。命题 28.2 给反向不等式，故 $\delta=\rho$、$\delta^2=12/5$。这次的通量估计并非仅仅一个保守上界，而是确实达到了对偶范数。

</div>

## 第二十九章

[返回本章](29_eigenvalue_cluster_residuals_and_certified_multiplicity.md)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 由于 $w$ 在两个模式上的平方系数均为 $1/2$，所以 Ritz 值为 $\nu=(0.5+0.2)/2=0.35$。残差是
$$
 r=\frac{(0.5-0.35)e_1+(0.2-0.35)e_2}{\sqrt2}
   =\frac{0.15}{\sqrt2}(e_1-e_2),
$$
范数为 $0.15$。目标窗口内只有 $0.5$，簇外最近谱值为 $0.2$，其与 $\nu$ 距离正好 $0.15$，其余均更远，因此指定的 $g$ 有效。定理 29.1 给 $\|(I-P)w\|_a\le0.15/0.15=1$，而实际距离为 $\|e_2/\sqrt2\|_a=1/\sqrt2$。此例的证书较为保守，并且没有达到命题 29.2 所需的严格小于一条件；要自动认证簇维数，仍需改善试探向量或获得更好的残差与距离证据。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 三个残差上界平方之和为 $0.01^2+0.02^2+0.02^2=0.0009$，平方根为 $0.03$。故
$$
 \|(I-P)W\|_{\mathrm{HS}}\le\frac{0.03}{0.04}=0.75.
$$
算子范数不超过相同上界，严格小于一，因此命题 29.2 的条件满足，窗口至少含有三个计重数的真实特征值。只能证明至少为三，不能由这个误差预算排除第四个特征值；要做到后者还需检验窗口两侧的编号界或其他维数上界。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 倒数谱窗口对应原特征值的闭区间 $[10,20]$。已知第三个特征值小于九，故前面三个编号都严格小于窗口左端点十；又知第六个特征值大于二十一，因此第六个及以后所有编号均严格大于窗口右端点二十。只有第四、第五个编号有可能落在窗口，而已认证窗口内至少有两个，故恰是编号四和五。若只能证明 $\lambda_6>19$，该下界并未排除 $\lambda_6$ 处于 $(19,20]$ 的可能，因此不能据此证明恰包含两个特征值。至少两个的认证仍有效。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 若 $Te=\theta e$，则 $w_1,w_2$ 各自取 $\nu=\theta$ 时残差均为零。但这两向量完全相同，不构成标准正交基；对应的 Gram 矩阵是
$$
 W^*W=\begin{pmatrix}1&1\\1&1\end{pmatrix}\ne I_2.
$$
非零系数 $(1,-1)^T$ 映射为零，故 $W$ 不单射，更不是等距嵌入。命题 29.2 的证明需要用 $\|Wc\|_a=\|c\|_2$ 排除 $PWc=0$，这一步在本构造中失效。重复提交同一振型不能增加空间维数；在应用定理前必须先对试探向量组做正交化并确认其秩。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 在能量归一化、倒数特征值 $\nu$ 的约定下，通量残差上界为
$$
 \rho\le0.004+\frac12\cdot0.003=0.0055.
$$
若簇外间隔已验证为至少 $0.02$，定理 29.1 给
$$
 \|(I-P)w\|_a\le\frac{0.0055}{0.02}=0.275.
$$
此结果是针对当前单位能量向量及倒数谱窗口的能量距离；若需换成质量范数的距离，则可以再用已验证的 Poincaré 常数上界，而不能直接把未经缩放的数值作为质量距离。

</div>

## 第三十章

[返回本章](30_cluster_polar_alignment_and_quadratic_ritz_errors.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 正交投影把 $w$ 变为 $(3/5)e_1$，所以 $E$ 的唯一列为 $(4/5)e_2$、$s=4/5$。有
$$
 B=W^*PW=(9/25),\qquad F=PW B^{-1/2}=e_1.
$$
（这里 $F$ 作为一列的等距嵌入，$F1=e_1$。）直接计算
$$
 \|w-F1\|_a^2=(-2/5)^2+(4/5)^2=\frac45.
$$
命题给的精确式为 $2(1-\sqrt{1-s^2})=2(1-3/5)=4/5$，与直接计算一致。上界 $2s^2=32/25$ 在这个角度较大的例子中不是紧的。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 试探向量构成精确二维空间的一组新的能量标准正交基，所以 $(I-P)w_i=0$ 对两列均成立，$s=0$。又因为 $T$ 在该精确重特征空间上等于 $\vartheta I$，所以
$$
 G_{ij}=a(Tw_j,w_i)=\vartheta a(w_j,w_i)=\vartheta\delta_{ij},
 \qquad G=\vartheta I_2.
$$
近似空间与精确空间完全相同，特征值的重数和数值也完全正确。如果执意逐个比较 $w_1$ 与 $e_1$，两者能量范数距离为 $\sqrt{2-\sqrt2}$ 不为零；但这种坐标基旋转并不是真实的谱空间误差，所以本章使用投影距离和整个 Ritz 谱，而非这种任意基底的逐项误差。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 目标空间只含 $e_2$，故簇外分量为 $\tau e_1$，$s=\tau$。精确倒数谱为 $\vartheta=1/2$，而 Ritz 值为
$$
 \nu=a(Tw,w)=\frac12(1-\tau^2)+\tau^2=\frac12+\frac{\tau^2}{2}.
$$
因此 $|\nu-\vartheta|=s^2/2$，确为平方量级，且当已验证全算子范数 $L\ge1$ 时不超过 $Ls^2$。倒数转回原问题后，近似原特征值是 $1/\nu=2/(1+\tau^2)$，低于真实的二，其误差绝对值为
$$
 2-\frac2{1+\tau^2}=\frac{2\tau^2}{1+\tau^2}.
$$
这不违背保形问题的全局编号上界：此处一维试探空间只是试图表示原算子的内点谱簇，未同时包含较小的原特征值所对应的空间，所以这个 Ritz 值的簇内匹配并非全局极小极大编号。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 由定理 29.1，算子角度平方界为
$$
 s^2\le\widehat s^2
 =\frac{2(0.001)^2}{(0.05)^2}=\frac1{1250}<1.
$$
将 $\alpha=0.1$、$L=0.5$ 和这个可信角度上界代入命题 30.3，
$$
 \left|\frac1{\nu_i}-\frac1{\vartheta_i}\right|
 \le \frac{0.5/1250}{(1-1/1250)(0.1)^2}
 =\frac{50}{1249}\approx0.04003.
$$
这适用于两个对应编号的原特征值。前提中已经证实簇的维数恰为二，因此可使用本章的等维对齐；同时 $\alpha$ 严格为正，控制了倒数转化的分母。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 仅一列有簇外分量，故 $\|E\|_{\mathrm{HS}}^2=s^2=0.02^2=0.0004$。定理 30.2 给每个倒数谱误差的统一上界 $Ls^2=0.5\cdot0.0004=0.0002$。若直接对四个统一上界求和，迹误差最多为 $4\cdot0.0002=0.0008$。而定理 30.4 直接根据实际的平方距离和得到
$$
 |\operatorname{tr}G-\operatorname{tr}H|
 \le L\|E\|_{\mathrm{HS}}^2=0.0002.
$$
这个整簇证书比直接累加最坏方向界小四倍，正是因为只有一列带有簇外误差。该例说明整体误差统计的意义，不需要推断只有哪个具体的谱值受到影响，因为簇内基旋转可能混合各向量所对应的谱信息。

</div>

## 第三十一章

[返回本章](31_legendre_endpoint_trace_and_sharp_p_inverse_scales.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**31.1** 当 $k=3$，低阶指数中和三奇偶相反的是零与二。故 $P_3'=P_0+5P_2$。由正交性，
$$
 \|P_3'\|_2^2=\|P_0\|_2^2+25\|P_2\|_2^2
 =2+25\cdot\frac25=12.
$$
这与 $k(k+1)=3\cdot4$ 一致。也可用 $P_3=(5x^3-3x)/2$ 直接微分核对展开。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**31.2** $P_0=1,P_1=x,P_2=(3x^2-1)/2$，所以
$$
 K_2(x,1)=\frac12+\frac32x+\frac52\frac{3x^2-1}{2}
 =\frac{15x^2+6x-3}{4}.
$$
在一处取值为 $9/2$；利用正交性，
$$
 \|K_2(\cdot,1)\|_2^2=\sum_{k=0}^2\frac{2k+1}{2}=\frac92.
$$
因而平方端点值除以范数平方为 $(9/2)^2/(9/2)=9/2$，恰等于定理的最优常数 $(2+1)^2/2$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**31.3** 物理区间的端点迹常数为 $(p+1)^2/h=25/(1/5)=125$。导数次数至多三，故导数端点迹常数为 $p^2/h=16/(1/5)=80$。它们分别用于函数平方端点值相对于函数平方体积范数的比较，以及导数平方端点值相对于导数平方体积范数的比较，不能互换。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**31.4** 对 $p=3$，公式 (31.3) 给
$$
 5=\frac{4\cdot5}{4}\le D_3\le\frac42\sqrt{3\cdot5}=2\sqrt{15}.
$$
参考区间长度为二；映射到长度四的物理区间后，导数与函数范数之比额外乘上 $2/4=1/2$，所以新常数的下界为 $5/2$，上界为 $\sqrt{15}$。长度增大使导数对函数的相对放大减小。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**31.5** 写 $v(x)=a+bx$，则 $\|v'\|_2^2=2b^2$、$\|v\|_2^2=2a^2+2b^2/3$。若 $b\ne0$，其比值平方至多三，并在 $a=0$ 时达到。若 $b=0$、$a\ne0$，比值为零。故 $D_1=\sqrt3$。公式 (31.3) 在 $p=1$ 给 $3/2\le D_1\le\sqrt3$，确实上下包夹且上界达到。加入常数分量只增加函数范数而不改变导数，故无法改进比值。

</div>

## 第三十二章

[返回本章](32_tensor_product_trace_and_hp_sipdg_penalties.md)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 竖直边的法向长度为 $h_x=1/4$，次数 $p_x=3$；水平边的法向长度为 $h_y=2$，次数 $p_y=5$。因此函数迹常数分别是
$$
 \frac{(3+1)^2}{1/4}=64,\qquad
 \frac{(5+1)^2}{2}=18.
$$
法向导数迹常数分别是 $3^2/(1/4)=36$ 与 $5^2/2=25/2$。即使竖直边本身长度比水平边更长，真正控制其通量迹的是与边垂直的长度，而非沿边长度。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 左单元相应尺度为 $2^2/(1/2)=8$，右单元为 $4^2/(1/8)=128$。取最大得 $w_e=128$，所以形式中实际乘在跳量平方边积分前的惩罚系数 $\sigma w_e=5\cdot128=640$。这比只考虑左侧尺寸和次数得到的系数大，因为公共边必须同时控制两侧平均通量。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 代入 $\sigma=5$ 得
$$
 a_h(v,v)\ge\tfrac12G(v)+(5-4)J(v)
 \ge\tfrac12[G(v)+J(v)].
$$
因为 $G+J$ 是范数平方，这证明正定。若 $\sigma=4$，该估计仅给 $a_h(v,v)\ge G(v)/2$，无法单靠它控制逐单元为非零常数、梯度为零但跳量非零的模式。因此仅凭此不等式不能宣布严格正定；实际是否正定需要进一步分析，不等式只是充分条件。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 精确阈值为 $p^2/h=9/(1/2)=18$。取任何非零的二次多项式 $q$ 达到该区间上左端迹的等号（由上一章反射并缩放再生核即可得到），且令
$$
 v(x)=-q(0)/12+\int_0^x q(s)\,ds .
$$
这是次数至多三的非零多项式。用单边能量完成平方式，最后平方项为零，且 $|q(0)|^2=18\|q\|_2^2$，故
$$
 a(v,v)=\left(1-\frac{18}{12}\right)\|q\|_2^2=-\frac12\|q\|_2^2<0.
$$
这具体构造了负能量模式，而不仅说明某个充分估计失效。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** $v'=b,v(0)=a$，所以
$$
 a(v,v)=hb^2+2ab+\tau a^2
 =\left(h-\frac1\tau\right)b^2+\tau(a+b/\tau)^2.
$$
若 $\tau>1/h$，两项对任何非零 $(a,b)$ 总和严格为正。若 $\tau=1/h$，取 $b\ne0,a=-b/\tau$ 得零能量；若 $\tau<1/h$，同一选择给负能量。因此正定的精确阈值为 $\tau>1/h$，与 $p^2/h$ 在 $p=1$ 时一致。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 当 $p=1$ 时，导数投影空间仅为常数，所以
$$
 \Pi_0u'=\frac12\int_{-1}^1u'(x)\,dx=\frac{u(1)-u(-1)}2.
$$
积分定义给出 $\mathcal I_1u(x)=u(-1)+(x+1)(u(1)-u(-1))/2$，它是连接两个端点的唯一线性函数。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 由 $u'=\phi_p$ 与全部次数至多 $p-1$ 的多项式正交，投影后的导数为零；又 $u(-1)=0$，所以 $\mathcal I_pu$ 为零函数。误差导数的范数恰为一。按引理 33.2，
$$
 u=a_p\phi_{p+1}-b_p\phi_{p-1},
 \qquad
 \|u-\mathcal I_pu\|_2=\sqrt{a_p^2+b_p^2}.
$$
两项正交，故平方范数没有交叉项；这个精确例子体现了反导数收益的 $p^{-1}$ 阶。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 因 $u'=3x^2=1+2P_2(x)$，投影到 $\mathbb P_1$ 得常数一，因此 $\mathcal I_2u(x)=-1+\int_{-1}^x1\,dt=x$。从误差导数的 Legendre 展开得到
$$
 \|(u-\mathcal I_2u)'\|_2^2=4\int_{-1}^1P_2^2=\frac85 .
$$
函数误差为 $x^3-x$，平方积分直接计算：
$$
 \|u-\mathcal I_2u\|_2^2
 =\int_{-1}^1(x^6-2x^4+x^2)\,dx
 =\frac27-\frac45+\frac23=\frac{16}{105}.
$$

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 代入物理单元误差界，
$$
 \|u-\mathcal I_{K,4}u\|_2
 \le\frac{0.2}{2\cdot4-1}\times0.01
 =\frac{1}{3500}.
$$
这是从已知导数误差得到的上界，不要求知道函数的更高阶导数。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 算子的定义由取端点值、线性正交投影及积分组成，因此线性且值域含于 $\mathbb P_p$。若 $u\in\mathbb P_p$，其导数已经属于 $\mathbb P_{p-1}$，投影不变，再由左端点微积分基本定理可知 $\mathcal I_pu=u$。故它是投影。对任意 $u,v\in H^1$，
$$
 \|(\mathcal I_pu-\mathcal I_pv)'\|_2
 \le\|(u-v)'\|_2,
$$
且由命题 33.1，其导数误差在全部同次多项式逼近中最小。只用导数半范数无法区分相差常数的函数，因为常数导数为零；定义中的端点值条件正是补齐该常数自由度。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1** 当 $s=1$，$F_{n,1}=(n+1)!/(n-1)!=n(n+1)$。于是 $p\ge1$ 时
$$
 \|v-\Pi_{p-1}v\|_2^2
 \le\frac1{p(p+1)}\int_{-1}^1(1-x^2)|v'(x)|^2\,dx .
$$
开方后界的系数为 $1/\sqrt{p(p+1)}$，其量级为 $p^{-1}$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2** 代入 $p=4,s=2$，
$$
 \frac{(p-s)!}{(p+s)!}=\frac{2!}{6!}=\frac1{360}.
$$
若 $\int_{-1}^1(1-x^2)^2|v''|^2=360$，定理 34.2 得尾项的平方范数不超过一，因此范数不超过一。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3** $h/2=1/4$，阶乘比为 $(3-2)!/(3+2)!=1/120$。能量半范数的系数为
$$
 (1/4)^2\sqrt{1/120}=\frac1{16\sqrt{120}} .
$$
函数误差系数再乘 $h/(2p-1)=(1/2)/5=1/10$，因此为 $1/(160\sqrt{120})$。两个系数都应乘物理单元上的 $\|u^{(3)}\|_2$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4** 两单元 $h=p=s=1$，每项能量误差平方的系数为
$$
 (1/2)^2\frac{0!}{2!}=\frac18 .
$$
故全域能量误差平方不超过 $(2^2+4^2)/8=5/2$，误差半范数至多为 $\sqrt{5/2}$。函数误差每项再乘 $h^2/(2p-1)^2=1$，因此本例给出的函数误差范数上界也为 $\sqrt{5/2}$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5** 连续真解为 $u(x)=x(1-x)$，其负二阶导为二，端点为零。它在每个人为单元上都是二次多项式，且公共节点处连续，所以只要所有 $p_j\ge2$，便有 $u\in V_h$。因此局部投影保持它不变，$\mathcal I_hu=u$。由定理 34.4 的 Ritz 等价得 $u_h=u$。也可直接由真解满足所有有限元测试方程、有限元解唯一性推出这一等式。

</div>

## 第三十五章

[回到本章习题](35_gauss_lobatto_quadrature_and_top_legendre_mode.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 节点为 $-1,1$，$P_1(x)=x$，两个权重都为一。所以 $Q(1)=2$、$Q(x)=0$，正等于积分。$Q(P_1^2)=2$，而 $\int P_1^2=2/3$，比值为三，即 $(2p+1)/p$ 在 $p=1$ 时的值。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** $P_2=(3x^2-1)/2$，节点为 $-1,0,1$，$P_2$ 的三点值为 $1,-1/2,1$。式 (35.1) 给权重 $1/3,4/3,1/3$。于是 $Q(x^4)=2/3$，而真实积分为 $2/5$；差 $4/15$。四次已超出 $2p-1=3$，所以不违反精确度。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** $\deg(uv)\le (p-1)+p=2p-1$，命题 35.1 保证精确。若原来的两个函数都在 $\mathbb P_p$，则求导后各至多 $p-1$ 次，故 $\deg(u'v')\le2p-2$，常系数刚度项也精确。若再乘一个非常数权，不一定还在精确次数范围内。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** $u=(2/3)(1-P_2)$，最高系数是 $-2/3$。在三个节点上只有 $u(0)=1$，故 $Q(u^2)=4/3$；直接积分 $1-2x^2+x^4$ 得 $2-4/3+2/5=16/15$。差为 $4/15$，也等于 $(1-2/5)(-2/3)^2$，与 (35.2) 一致。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 若 $x=a+(H/2)(t+1)$，则真实积分与每个求积权都乘同一个 $H/2$。参考基函数拉到物理区间后，$h_p,\gamma_p$ 都乘 $H/2$，函数在这套拉回基中的系数不变。所以平方范数差整体乘 $H/2$，两个平方范数之比及最优上下界都不变。

</div>

## 第三十六章

[回到本章习题](36_rank_one_exact_mass_and_tensor_product_spectrum.md#习题)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** $W=I$，$v=(-1,1)^\mathsf T$，$\gamma=2$、$b=2/3$，故
$$
 M=I-\tfrac13 vv^\mathsf T=
 \begin{pmatrix}2/3&1/3\\1/3&2/3\end{pmatrix},
 \qquad M^{-1}=I+vv^\mathsf T=
 \begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$
相乘时两个对角元都是 $4/3-1/3=1$，两个非对角元均为零。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 对载荷 $f$，逆矩阵的修正项恰是 $\bigl(1/b-1/\gamma\bigr)v(v^\mathsf T f)$，所以条件 $v^\mathsf T f=0$ 使它消失。若 $f=Wv$，有 $W^{-1}f=v$、$v^\mathsf T f=\gamma$，故 $M^{-1}f=(\gamma/b)v$。$p=2$ 时 $\gamma=1,b=2/5$，比值为 $5/2$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 一维 $r=2/5$。二维归一化精确质量的特征值为 $1,2/5,4/25$，依次重数 $4,4,1$。质量差中第一组完全相同，其余五个方向有正的差，所以其秩为五。最小特征值 $4/25$ 对应两个方向都取最高模态；此时 $W_d/M_d$ 的最大 Rayleigh 商为 $25/4$，正是 (36.2) 的最优倍数。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** $K$ 在 $(1,1)$ 方向为零，在 $(-1,1)$ 方向的特征值为一。$W=I$，故集中本征值为 $0,1$；精确质量 $M$ 在 $(-1,1)$ 上的特征值为 $1/3$，故精确广义本征值为 $0,3$。本题 $r=1/3$、$d=1$，非零者满足 $1=r\cdot3$，达到下界。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 张量积分下，Legendre 多重指标基两两正交；节点求积也保持正交，因为在不同的某一维上，两个多项式次数相加至多 $2p-1$。某个固定指标的平方范数倍率是 $\prod_{j:\,k_j=p}(\gamma/b)$。空乘积为一，若有至少一个方向到 $p$，则倍率严格大于一。因此总平方范数差是若干非负项的和，仅当这些有较大倍率的指标系数全为零时取零。

</div>


## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

三节点为 $(-1,0,1)$，权为 $(1/3,4/3,1/3)$。相应基为 $\ell_0=(\xi^2-\xi)/2,\ell_1=1-\xi^2,\ell_2=(\xi^2+\xi)/2$，逐一求导得
$$
 D=\begin{pmatrix}-3/2&2&-1/2\\-1/2&0&1/2\\1/2&-2&3/2\end{pmatrix},
 \quad W=\frac13\operatorname{diag}(1,4,1).
$$
因此 $WD=\begin{pmatrix}-1/2&2/3&-1/6\\-2/3&0&2/3\\1/6&-2/3&1/2\end{pmatrix}$，加上其转置就得到 $\operatorname{diag}(-1,0,1)$。再直接相乘，
$$
 D^\mathsf T WD=\frac16\begin{pmatrix}7&-8&1\\-8&16&-8\\1&-8&7\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

公式 (36.1) 给 $W-M=c(Wv)(Wv)^\mathsf T$，其中 $v_i=P_p(x_i)$。对任意 $z$，$Dz$ 是某个 $\mathbb P_{p-1}$ 多项式 $r$ 的节点值。因 $P_pr$ 次数至多 $2p-1$，$v^\mathsf T WDz=Q(P_pr)=\int P_pr=0$，最后由 Legendre 正交性。故 $(W-M)Dz=c(Wv)v^\mathsf T WDz=0$ 对所有 $z$ 成立。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

按周期节点 $(y_0,y_1,y_2)$ 排列，三个单元分别连接 $(0,1),(1,2),(2,0)$。线性参考单元 $W=I_2$，$WD=\tfrac12\begin{pmatrix}-1&1\\-1&1\end{pmatrix}$。物理质量为 $(h_j/2)I_2$，组装得到
$$
 H=\frac12\operatorname{diag}(h_1+h_3,h_1+h_2,h_2+h_3),
 \quad Q=\frac12\begin{pmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{pmatrix},
 \quad G=H^{-1}Q .
$$
每一行与每一列的和都为零，并且 $Q^\mathsf T=-Q$，故 $G\mathbf1=0,\mathbf1^\mathsf THG=0,G^\mathsf TH=-HG$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

左单元斜率为 $(1-0)/1=1$，右单元斜率为 $(7-1)/3=2$。一次元两个物理端点的求积权均为单元长度的一半。因此公共端点的权平均为 $(\frac12\cdot1+\frac32\cdot2)/(\frac12+\frac32)=7/4$。它不是任一侧的导数；连续拼接并未要求导数连续。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

将 $u^+=u-a\tau Gu$ 的平方展开，
$$
 \mathcal E(u^+)-\mathcal E(u)
 =-a\tau u^\mathsf THGu+\frac{a^2\tau^2}{2}(Gu)^\mathsf THGu
 =\frac{a^2\tau^2}{2}\|Gu\|_H^2 .
$$
如 $a\ne0,\tau>0,Gu\ne0$，变化严格为正。斜对称空间离散控制连续时间的二次型；显式 Euler 新添了一个恒非负的二阶项。除退化情形外它不是能量保持的时间推进。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

次数条件保证 $\mathcal I_p(fg)=fg$；微分 $D$ 在节点上精确表示该插值多项式的导数，故得到真实乘积法则 $(fg)'=f'g+fg'$。对 $p=1$ 的端点 $-1,1$，$f=g=\xi$，乘积插值是常数 $1$，节点导数均为零。真实导数 $2\xi$ 的节点值则为 $(-2,2)$，因此离散乘积法则不成立。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

由习题37.3，$H=I_3,G=Q$。所以 $Ga=(-1/2,1,-1/2)^\mathsf T$。对 $\dot u=-L_a u$，式 (38.2) 后的质量配对公式给
$$
 \dot{\mathcal M}(0)=\frac12(Ga)^\mathsf THu(0)
 =\frac12(1/4+1+1/4)=\frac34.
$$
能量导数却恒为零，由定理38.1，两个性质不是等价的。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

两组参数均满足 $2\alpha+\beta=1$。该初值的 $S=16/3$，故能量导数 $-(\alpha-\beta)S$ 分别为 $-8/3$ 与 $16/3$。二者以权重 $\theta,1-\theta$ 线性组合，系数为 $\alpha=\theta/2,\beta=1-\theta$。要求 $\alpha=\beta$ 即 $\theta=2/3$，得到两系数均为 $1/3$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

若 $u=c\mathbf1$，则 $Gu=0$ 且 $G(u\odot u)=c^2 G\mathbf1=0$。所以常向量给平衡解；多项式有限维方程的唯一性保证常值初值一直保持原值。任意初值则有
$$
 H_{ii}|u_i(t)|^2\le u(t)^\mathsf THu(t)=2\mathcal E(u(0)),
 \qquad |u_i(t)|\le\sqrt{2\mathcal E(u(0))/H_{ii}} .
$$
分母为正，所得上界时间无关。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

令 $v=(u^{n+1}+u^n)/2$。将 (38.5) 左乘 $\mathbf1^\mathsf TH$，利用 $\mathbf1^\mathsf THF(v)=0$，即得质量差为零。将它左乘 $v^\mathsf TH$，对称性的平方差恒等式给
$$
 \mathcal E(u^{n+1})-\mathcal E(u^n)
 =v^\mathsf TH(u^{n+1}-u^n)=-\tau v^\mathsf THF(v)=0 .
$$
显式 Euler 则为 $u^+=u^n-\tau F(u^n)$，直接展开平方且用 $u^\mathsf THF(u)=0$，得 $\mathcal E(u^+)-\mathcal E(u^n)=\tau^2 F(u^n)^\mathsf THF(u^n)/2$。除非当前右端为零（或步长为零），它严格增加能量。

</div>
