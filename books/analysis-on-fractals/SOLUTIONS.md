# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.4，唯一的最小延拓在三个中点依次取值
$$
x_*=\frac{4-2+0}{5}=\frac25,\qquad
y_*=\frac{2-2+0}{5}=0,\qquad
z_*=\frac{4-1+0}{5}=\frac35.
$$
按式（1.1）的顺序，外框六项的分子分别是 $64,49,25,0,9,49$，中点连线三项的分子分别是 $4,9,1$，共同分母是 $25$。因此
$$
\mathcal E_1(u_*)=\frac{196}{25}+\frac{14}{25}=\frac{42}{5}.
$$
零层的三个差值是 $3,-1,-2$，故 $\mathcal E_0(2,-1,0)=9+1+4=14$，所求比例为 $(42/5)/14=3/5$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 此时 $x=(a+b)/2$、$y=(b+c)/2$、$z=(c+a)/2$。沿旧边 $AB$ 的两个小边平方差各为 $(a-b)^2/4$，合计 $(a-b)^2/2$。沿 $BC$、$CA$ 得到的合计分别为 $(b-c)^2/2$、$(c-a)^2/2$，所以外框能量为 $\mathcal E_0(a,b,c)/2$。

中点连线的差值为
$$
x-y=\frac{a-c}{2},\qquad
y-z=\frac{b-a}{2},\qquad
z-x=\frac{c-b}{2}.
$$
平方后相加，得到中点连线能量 $\mathcal E_0(a,b,c)/4$。因此 $\mathcal E_1(u)=\frac34\mathcal E_0(a,b,c)$。由命题 1.6，
$$
\mathcal E_1(u)-M(a,b,c)
=\left(\frac34-\frac35\right)\mathcal E_0(a,b,c)
=\frac{3}{20}\mathcal E_0(a,b,c).
$$
这个差恰在 $a=b=c$ 时为零。所以只有常值边界的端点平均延拓才是最小能量延拓。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 令 $s=x+y+z$。若 $x,y,z$ 确实来自一组角值的最小延拓，则由命题 1.4 的三个中点公式相加可得 $s=a+b+c$。把中点公式改写为
$$
5x=2s-c,\qquad 5y=2s-a,\qquad 5z=2s-b.
$$
因此角值只能是
$$
(a,b,c)=(2s-5y,\;2s-5z,\;2s-5x).
$$
反过来，这样取出的三个角值之和为 $6s-5(x+y+z)=s$。代回命题 1.4 的公式，所得最小延拓的中点值依次就是 $x,y,z$。这证明了存在性和唯一性。

把三个改写后的中点公式两两相减，得到
$$
x-y=\frac{a-c}{5},\qquad
y-z=\frac{b-a}{5},\qquad
z-x=\frac{c-b}{5}.
$$
平方后相加，得到 $\frac1{25}\bigl((a-c)^2+(b-a)^2+(c-b)^2\bigr)=\frac1{25}\mathcal E_0(a,b,c)$。这是等式，在零层能量为零时也成立。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记另外两个中点增量为 $q=y-y_*$、$r=z-z_*$。由式（1.3），取 $p=t$ 后，待最小化的能量超出量为
$$
2(t^2+q^2+r^2)+(t-q)^2+(q-r)^2+(r-t)^2.
$$
令 $s=(q+r)/2$、$d=(q-r)/2$，于是 $q=s+d$、$r=s-d$。代入上式并配方，得到
$$
\begin{aligned}
2t^2+4s^2+2(t-s)^2+10d^2
&=\frac{10}{3}t^2+6\left(s-\frac t3\right)^2+10d^2.
\end{aligned}
$$
由于 $s,d$ 可以独立取任意实数，最小值在 $s=t/3$、$d=0$ 时唯一达到。所求取值为 $y=y_*+t/3$、$z=z_*+t/3$，能量比原最小能量多出 $\frac{10}{3}t^2$。若 $t=0$，就恢复原来的最小延拓。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 先固定一层图上的全部顶点值，记为 $g:V_1\to\mathbb R$，其中 $g|_{V_0}=f$。三个角上的闭小三角形两两只共一个一层顶点。例如，过 $X$ 且垂直于 $AB$ 的直线把 $AXZ$ 和 $BXY$ 分在两侧：$Z$ 和 $Y$ 在 $AB$ 上的正投影分别是 $AX$ 和 $XB$ 的中点，所以两三角形在分界线上都只有 $X$。沿 $BC$、$CA$ 作相同的分界，分别得到另外两对的公共点 $Y$、$Z$。因此，三个小三角形各自细分时，不会共用新加入的点或新边。

对每个小三角形，把 $g$ 在它三个角上的值视为局部边界。命题 1.6 表明，该三角形内部的细分能量最小值是它原来三条边能量之和的 $3/5$；命题 1.4 给出唯一达到该值的局部延拓。由于新点不共用，三个局部最小值可以同时达到。又因三个小三角形原来的边合起来恰好是 $F_1$，每条只出现一次，所以固定 $g$ 后，新图的最小能量为
$$
\frac35\,\mathcal E_1(g).
$$

现在让 $g$ 在保持 $g|_{V_0}=f$ 的条件下变化。再用命题 1.6，得到新图的最小能量
$$
\frac35\left(\frac35\,\mathcal E_0(f)\right)=\frac9{25}\mathcal E_0(f).
$$
若 $g$ 不是一层的最小延拓，则固定该 $g$ 后能达到的最低值也严格高于这个数。由命题 1.4，达到总最小值的 $g$ 因而唯一；固定这个 $g$ 后，三组新点值也必须分别取各自唯一的局部最小延拓。所以新图上的最小赋值唯一。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解**

记三个内点的值为 $X,Y,Z$。由定义 2.1 的邻点平均条件，
$$
3X=a+b+Y,\qquad 2Y=X+Z,\qquad 2Z=Y+b.
$$
后两式给出 $Y=(2X+b)/3$、$Z=(X+2b)/3$。代入第一式得 $7X=3a+4b$，所以
$$
X=\frac{3a+4b}{7},\qquad
Y=\frac{2a+5b}{7},\qquad
Z=\frac{a+6b}{7}.
$$
图连通且有边界点，命题 2.3 保证这就是唯一解。

删去 $xt$ 后，图成为路径 $s-x-y-z-t$。每个内点等于两邻点的平均，这等价于沿路径相邻两步的值差相等。从 $s$ 到 $t$ 共四步，每步增加 $(b-a)/4$，故 $x$ 的值变成 $(3a+b)/4$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解**

命题 2.2 保证 $0\le h_b\le 1$。若 $x$ 在边界上，题中的等价关系由给定边值和零长路径约定直接成立。

设 $x$ 是内点。若存在题述路径，从终点 $b$ 开始沿路径倒推。每一步到达的内点都有一个取正值的邻点，而其他邻点取值非负。由于权为正，邻点的加权平均也为正，最终得到 $h_b(x)>0$。

反过来，若没有这样的路径，令 $S$ 为只保留内点及内点之间的边时，包含 $x$ 的连通分量。记 $N$ 为原图中与 $S$ 相邻的边界点集。原图中从 $x$ 可走到边界，取第一次到达边界的点就说明 $N$ 非空。又因为没有题述路径，$b\notin N$。在由 $S\cup N$ 及其内部所有边构成的图上，每个 $S$ 中的点保留了全部邻点，因此 $h_b$ 在 $S$ 依旧调和。这个图连通，取 $N$ 为边界时边值全为零，命题 2.2 给出 $h_b=0$ 于 $S$，特别是 $h_b(x)=0$。

由命题 2.3 的线性，
$$
Hf(x)=\sum_{b\in B}f(b)h_b(x).
$$
把 $f$ 取为常数 $1$，它的唯一延拓也是常数 $1$，所以 $\sum_{b\in B}h_b(x)=1$。这些系数非负，故上式确实是凸组合。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解**

固定旧顶点 $x$。按定义 2.6 后的相交性质，每只以 $x$ 为角的 $m$ 级三角形为它贡献两个旧邻点。细分后，在这只父三角形内，$x$ 的新邻点恰是两条邻边的中点。不同父三角形不会贡献同一个邻点。

在其中一只父三角形内，设 $x$ 的值为 $a$，另两角的值为 $b,c$。旧的两个邻点对 $\Delta_m v(x)$ 的贡献是 $(b-a)+(c-a)$，新的贡献由式（2.1）算得
$$
\left(\frac{2a+2b+c}{5}-a\right)
+\left(\frac{2a+b+2c}{5}-a\right)
=\frac35\bigl((b-a)+(c-a)\bigr).
$$
对所有以 $x$ 为角的父三角形相加，就得到所求等式。

第 $0$ 级没有内点。若第 $m$ 级已经调和，上式保证旧内点在第 $m+1$ 级仍调和。每个新中点的邻点都在它所属的父三角形内，式（2.1）又正是第一章 1.2 节给出的、固定三角值后满足三个中点平均条件的解。因此新内点也调和。递归始终保留边界值，各级图均连通，故由命题 2.2 的比较结论，各级解都是唯一的。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解**

第一个角始终是 $p_0$，值始终为 $a$。由式（2.1），
$$
b_{m+1}-a=\frac{2(b_m-a)+(c_m-a)}5,\qquad
c_{m+1}-a=\frac{(b_m-a)+2(c_m-a)}5.
$$
令 $S_m=(b_m+c_m)/2-a$、$D_m=(b_m-c_m)/2$。两式相加、相减，分别得到 $S_{m+1}=\frac35 S_m$、$D_{m+1}=\frac15 D_m$。由 $b_0=b,c_0=c$，可得
$$
\begin{aligned}
b_m&=a+\left(\frac35\right)^m\left(\frac{b+c}{2}-a\right)
       +\left(\frac15\right)^m\frac{b-c}{2},\\
c_m&=a+\left(\frac35\right)^m\left(\frac{b+c}{2}-a\right)
       -\left(\frac15\right)^m\frac{b-c}{2}.
\end{aligned}
$$
取 $a=2,b=c=7$，则 $b_m=c_m=2+5(3/5)^m$，而第一个角的值仍是 $2$。振幅恰为 $5(3/5)^m$，每一级都达到命题 2.8 的上界。因此不存在更小的统一收缩因子。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解**

记外边 $[p_0,p_1]$ 为 $L$。$F_0(L)$ 和 $F_1(L)$ 是它的两半，合起来仍是 $L$。逐次二分可知，对每个 $m$，$L$ 被只用字母 $0,1$ 的所有 $m$ 级线段 $F_w(L)$ 覆盖。这些线段分别属于相应的 $T_w$，所以 $L\subseteq K_m$ 对每个 $m$ 成立，因而 $z\in L\subseteq K$。

用 $p_1-p_0,p_2-p_0$ 为基向量、以 $p_0$ 为原点写坐标。三个初始角的坐标都是整数。应用一次 $F_i$，就是把原坐标加上 $p_i$ 的坐标后除以 $2$。因此 $V_m$ 中每个点的两个坐标都是 $2^{-m}$ 的整数倍。$z$ 的第一坐标是 $1/3$，不可能是 $2^{-m}$ 的整数倍，所以 $z$ 不在任何 $V_m$ 中。

给定边值 $f$，取命题 2.10 的连续解 $u$。把 $u$ 仅在 $z$ 处增加 $1$，得到的函数与 $u$ 不同，却在每个 $V_m$ 上具有完全相同的限制，故仍满足给定边值和逐层调和条件。命题 2.10 的证明已说明各层顶点的并在 $K$ 中稠密。沿顶点趋近 $z$ 时，修改后的函数值仍趋向 $u(z)$，而不是修改后的点值。这正是去掉连续性后多出来的解。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 在命题 3.5 的能量差公式中，取 $v(x)=t$，其余点的改变量为零。只有与 $x$ 相接的 $d_m(x)$ 条边贡献平方项，因此能量改变量为
$$
\bigl(L_m u(x)-f(x)\bigr)t+\frac{d_m(x)}2t^2.
$$
度数为正，配方可知唯一使这次改动后的能量最小的取值为
$$
t=\frac{f(x)-L_m u(x)}{d_m(x)}.
$$
若单改 $x$ 不能降低能量，则 $t=0$ 已是这条抛物线的最小点，所以 $L_m u(x)=f(x)$。若每个内点都如此，$u$ 便满足定义 3.3 的全部内点方程，又已有给定边值。由命题 3.5，它是唯一全局最小点。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 在 $p_{ij}$ 的方程中，把两个外角邻点的项移到右端，就要给源加上 $g(q_i)+g(q_j)$。按题给顺序，这三个和是 $(1,-1,0)$。所以，利用例题 3.10 的 $A_1$ 和 $G_1$，零源解的内点向量为
$$
h_g|_{I_1}=G_1(1,-1,0)^{\mathsf T}
=(1/5,-1/5,0)^{\mathsf T}.
$$
带源解和零源解之差有零边值，其内点向量为
$$
(u-h_g)|_{I_1}=G_1(2,-2,1)^{\mathsf T}
=(1/2,-3/10,3/10)^{\mathsf T}.
$$
因此带源解的内点值依次是 $7/10,-1/2,3/10$，外角值仍由 $g$ 给定。总外力为 $1$，但在 $p_{12}$ 处，带源解比零源解低 $3/10$。比较原理所用的是逐点的源次序，源的总和不能代替它。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 令 $w=u_1-u_2$，并取试函数 $v=a+bT_m$。由 $T_m|_B=0$，$v$ 的边值为 $a$，所以 $w$ 和 $-w$ 在边界都不超过 $v$。常数的 $L_m$ 为零，且 $L_m T_m=1$ 在内点成立，故
$$
L_m w=f_1-f_2\le b=L_m v,\qquad
L_m(-w)=f_2-f_1\le b=L_m v.
$$
分别对 $w,v$ 和 $-w,v$ 应用命题 3.6，得到 $w\le v$ 且 $-w\le v$，即所求估计。

给定 $a,b\ge 0$，取 $g_2=f_2=0$，再取 $g_1$ 在边界恒为 $a$、$f_1$ 在内点恒为 $b$。两组数据的最大差恰好是 $a,b$。由命题 3.5，$u_2=0$，$u_1=a+bT_m$。又因 $T_m$ 在内点为正、在边界为零，$u_1-u_2\ge 0$，所以每个顶点都取等号。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 大三角形的旋转和反射能实现三个外角的任意置换。细分规则在这些变换下不变，因此每一类中的任意两个点都能由这样的图对称变换相互映到。边值和源也不变；变换后的函数仍解同一个问题。由命题 3.5 的唯一性，同类点的值相同。

依题目顺序把三类的值记为 $a,b,c$。逐类查看邻点：

- 每个旧中点属于两个第一级角三角形。在每个角三角形内，它沿两条旧边各连到一个新中点，值分别为 $b,c$。
- 一个值为 $b$ 的点位于外角和旧中点之间。它连到这两个端点，也连到同一第一级角三角形内另两个边中点。所以邻点值为 $0,a,b,c$。
- 一个值为 $c$ 的点位于两个旧中点之间。它连到这两个端点和同一角三角形内的另两个边中点，所以邻点值为 $a,a,b,b$。

每处的源为 $1$，于是
$$
\begin{cases}
4a-2b-2c=1,\\
3b-a-c=1,\\
4c-2a-2b=1.
\end{cases}
$$
第一式减第三式得 $6(a-c)=0$。代入 $a=c$，第一式化为 $a-b=1/2$，第二式化为 $3b-2a=1$。解得 $b=2$、$a=c=5/2$。

外角仍为零，三个旧中点却都从例题 3.10 中的 $1/2$ 升到了 $5/2$。第 2.3 节的旧点保留结论假定外角边值不变、各级内点都取邻点平均；这里的源为 $1$，不满足零源条件。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 把 $L_m u(x)$ 对全体顶点求和，每条边的两端分别贡献 $u(x)-u(y)$ 和 $u(y)-u(x)$，恰好抵消。因此任何可解的 $F$ 都满足 $\sum_{x\in V_m}F(x)=0$。

为证充分性，先求全图算子 $L_m$ 的核。若 $L_m w=0$，按命题 3.5 证明中的逐边归并法，
$$
0=\sum_{x\in V_m}w(x)L_m w(x)
=\sum_{\{x,y\}\in E_m}\bigl(w(x)-w(y)\bigr)^2.
$$
每条边上的差都是零，由引理 3.2 的整图连通性，$w$ 为常数。反过来，所有常数都在核中，所以核的维数为 $1$。设 $N=|V_m|$，由有限维线性代数的秩与零度公式，$L_m$ 的像有维数 $N-1$。它包含在总和为零的子空间中，而后者也有维数 $N-1$，因为总和条件是一条非零线性约束。两个空间因此相等，故总和为零就足以保证有解。

任意两解之差在核中，因而是常数；给一组解加任意常数也仍是解。特别地，若给全图每个顶点都施加一份正的力，又不固定外角，这个问题便无解。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 的题解。** 取边值 $e_j$，即在 $j$ 取 $1$、在其余边界点取 $0$，记命题 4.2 给出的无源延拓为 $u$。每个内部点的电位是相邻点电位的电导加权平均。若全网最大值大于 $1$，取得最大值的点必在内部，而加权平均等于最大值迫使它的所有邻点也取这个值。沿通向边界的路径传递，就与边值不超过 $1$ 矛盾。对最小值同理，故 $0\le u_v\le 1$。

由于 $i\ne j$，$u_i=0$，所以
$$
S_{ij}=(Lu)_i=-\sum_{v:\{i,v\}\in E}c_{iv}u_v\le 0.
$$
若有一条从 $j$ 到 $i$ 且中间顶点都在内部的路径，从 $u_j=1$ 出发，沿途每个内部点的加权平均中都有一个正电位项，因此一直传到 $i$ 的前一个顶点时，电位仍为正。若 $i,j$ 直接相邻，则 $u_j=1$ 本身就贡献一项。两种情形都使 $S_{ij}<0$。

反过来，若 $S_{ij}<0$，则 $i$ 有一个电位为正的邻点 $v$。若 $v$ 在边界，只能是 $j$。若 $v$ 在内部，考虑只保留内部点与内部边后含 $v$ 的连通分量。这个分量必须与 $j$ 相邻：否则它所邻接的边界点电位全为零，根据命题 4.2，分量内唯一的无源延拓就是零，与 $u_v>0$ 矛盾。因此可以从 $i$ 经 $v$ 沿该内部连通分量走到 $j$，得到所需路径。

最后，在每对满足 $S_{ij}<0$ 的边界点之间接一条电导为 $-S_{ij}$ 的边，其余点对不接。这样得到的拉普拉斯矩阵具有相同的非对角元；命题 4.2 给出 $S$ 的行和为零，故对角元也相同。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 的题解。** 因为 $W$ 包含 $B$，各连通分量都碰到 $W$，所以可以用命题 4.2 先保留 $W$。记所得能量为 $F_W(z)=\min_{u_W=z}\mathcal E(u)$。对固定的 $b\in\mathbb R^B$，
$$
\min_{z_B=b} F_W(z)
=\min_{z_B=b}\min_{u_W=z}\mathcal E(u)
=\min_{u_B=b}\mathcal E(u).
$$
第二个等号成立，是因为每个满足 $u_B=b$ 的电位恰好进入 $z=u_W$ 所对应的那一组；右侧的极小点也保证左侧能取到极小值。若要将第二次最小化写成 Schur 消元，第一次所得矩阵在 $W\setminus B$ 上的主块仍正定：由命题 4.2，零能量向量在各分量的 $W$ 上分别为常值，一旦在 $B$ 上取零就只能全为零。由对称二次型确定矩阵，两种顺序所得响应一致。

推论 4.7 给出
$$
S_{G_5,V_3}=\frac9{25}L_3.
$$
从 $V_3$ 再消到 $V_0$ 时，正因子 $9/25$ 可提出最小号，余下的是 $G_3$ 对 $V_0$ 的消元。因此
$$
S_{G_5,V_0}=\frac9{25}\frac{27}{125}L_0
=\frac{243}{3125}L_0.
$$
在 $G_3$ 中，相邻顶点对应的非对角元为 $-1$，而任意两个原始外角已经不相邻，对应元为零。这两种矩阵元在乘以 $9/25$ 后仍不相同。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 的题解。** $x$ 与 $a,y,b,c$ 相邻，$y$ 与 $a,x,d,e$ 相邻。按命题 4.9 的内部平衡，接点注入 $f_x$ 在整网中只计一次，故
$$
4u_x-u_y=1+f_x=2,\qquad 4u_y-u_x=1+f_y=1.
$$
解得 $u_x=3/5$，$u_y=2/5$。

算边界电流时还要扣除固定边界注入。$a$ 向 $x,y$ 净送出 $2-u_x-u_y=1$；$b,c$ 各需补给 $-u_x$；$d$ 需补给 $-u_y$。在 $e$，电阻电流仍为 $-u_y$，但固定注入为 $-1$，所以电极补给量为 $-u_y+1$。按 $a,b,c,d,e$ 排列，
$$
r=\left(1,-\frac35,-\frac35,-\frac25,\frac35\right)^{\mathsf T}.
$$
其分量和为零，与本题的固定注入总和为零一致。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 的题解。** 有解时，$(Lu)_I=f_I$ 且 $(Lu)_B=f_B+r^\ast$。每条边对 $(Lu)_v$ 的贡献在两个端点处互相抵消，因此 $\sum_{v\in V}(Lu)_v=0$。这给出了必要条件。

反过来，设总和条件成立。由命题 4.9，要找的边值满足 $Sb=r^\ast+g$。先取零边值作一次带源延拓，其电极补给电流为 $-g$。同样用总电流为零，得到 $\sum_{v\in B}g_v=\sum_{v\in V}f_v$。所以 $r^\ast+g$ 的分量和为零。由命题 4.2 和连通性，$S$ 对称，零空间恰为常向量。它的像空间包含在分量和为零的子空间中，两者维数都是 $|B|-1$，所以相等。这证明了 $Sb=r^\ast+g$ 有解，且所有边值解只差一个常数。

命题 4.9 保证每个边值都有唯一的内部延拓。把一个解在全网上加同一个常数不改变 $Lu$，因此边界上相差的那个常数也正是整个电位向量的差。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 的题解。** 固定任意边值，设原来的电位为 $u$。因为 $h_B=0$，$u+h$ 仍有同一边值，且
$$
\bigl(L(u+h)\bigr)_I=f_I+(Lh)_I.
$$
由命题 4.9 的唯一性，这就是改变注入后的电位。边界处的电阻电流增加了 $(Lh)_B$，固定注入也增加了同一个量，所以二者的差不变。

例如，取两个边界点 $a,b$ 和两个内部点 $x,y$。用四条单位电导边把 $x,y$ 各自接到 $a,b$，不加其他边。令 $h_a=h_b=0$、$h_x=1$、$h_y=-1$。则 $(Lh)_a=(Lh)_b=0$，而 $(Lh)_x=2$、$(Lh)_y=-2$。比较全网无注入和在 $x,y$ 分别固定注入 $2,-2$ 的两种情况：边界固定注入都为零，内部电位不同，但无论怎样设定 $a,b$ 的电位，两个电极的补给电流都完全相同。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 第一级九条边中，外框六条小边的端点分别为 $0,1$，各贡献 $1$；另三条边把取值为 $1$ 的中点相连，贡献为零。所以 $\mathcal E_1(f)=6$。以后全按调和法填，每轮未重标能量乘 $3/5$，故 $\mathcal E_2(f)=18/5$；另一方面所有 $E_m(f)$ 在 $m\ge1$ 时都等于 $E_1(f)=10$，所以 $E(f)=10$。在靠 $p_0$ 的三角形，三个角值为 $(0,1,1)$。按式（2.1），两条接 $p_0$ 的边的中点值同为 $(0+2+1)/5=3/5$，对边中点值为 $(2+2+0)/5=4/5$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 三块是覆盖 $K$ 的闭集，每块上的函数连续，交点取值一致。任一闭集的原像是三个闭块中相应原像的并，所以 $f$ 连续。第一级只有靠 $p_0$ 那块有非零边差；其角值为 $(1,0,0)$，故 $\mathcal E_1(f)=2$。$f=H_1 f$，命题 5.5 给出 $E(f)=E_1(f)=10/3$。若只固定最外三个角，则 $E_0(f)=2$，由推论 5.6，最小能量就是 $2$。再次用式（5.2）取极限，得 $E(f-H_0 f)=10/3-2=4/3$。额外代价来自坚持在两个相接角都取零。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 取 $F_0^m(T)$ 中接到 $p_0$、朝 $p_1$ 的那条边。它长 $2^{-m}$，两端是第 $m$ 级顶点，函数值为 $0$ 与 $2^{-m/4}$。仅这条边就给出
$$
E_m(f)\ge(5/3)^m(2^{-m/4})^2=\left(\frac{5}{3\sqrt2}\right)^m.
$$
右边的底数大于 $1$，故 $E(f)=+\infty$。连续性只保证每条越来越短的边上的温差趋于零；这里这条边的温差确实趋于零。能量先平方，再乘随 $m$ 增长的因子。两件事并不矛盾。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 令 $g=H_\ell f$。它在 $V_\ell$ 上与 $f$ 相同，也就在 $V_k$ 上与 $f$ 相同，因此 $H_k g=H_k f$。由命题 5.5，$E(g)=E_\ell(f)$，并且 $E_k(g)=E_k(f)$；再把 $g$ 代入该命题的差能量公式，得 $E(H_\ell f-H_k f)=E_\ell(f)-E_k(f)$。特别地，$E(H_{k+1}f-H_k f)=E_{k+1}(f)-E_k(f)$。两函数都在 $V_k$ 上与 $f$ 相同，所以增量在那里等于零。从 $k=0$ 加到 $k=N-1$，右边望远镜化为 $E_N(f)-E_0(f)$；当 $f$ 有有限能量时，令 $N\to\infty$ 就得到所求级数。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 令 $r_m=F_0^m(p_1)$。由第二章练习 2.4，在角值 $(1,0,0)$ 下，$u(r_m)=1-(3/5)^m$；也可直接用式（2.1）看出，与 $u(p_0)$ 的差每次乘 $3/5$。而 $|r_m-p_0|=2^{-m}$，所以
$$
\frac{|u(r_m)-u(p_0)|}{|r_m-p_0|^\alpha}
=\left(\frac35\,2^\alpha\right)^m.
$$
底数大于 $1$，且 $r_m$ 终会进入任意给定邻域，因此这个比值不可能被同一个 $C$ 约束。这与例题 5.4 的 $E(u)=2$ 不矛盾：逐层能量有限并不要求该点满足任意指定指数的幂次估计。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 先把考虑的空间限制到第一级的点值。对同一组第一级读数，推论 5.6 给出后续按调和规则填值时能量最小，恰等于 $E_1$。所以只须在第一级图上最小化未重标能量 $\mathcal E_1$，然后乘上 $5/3$。由命题 2.3，固定 $p_0,q_{12}$ 后有限图能量最小解唯一，各自由顶点调和。交换 $p_1,p_2$ 的镜面对称保持指定数值，故 $q_{01},q_{02}$ 的值同为 $a$，$p_1,p_2$ 同为 $c$。在 $p_1$ 的调和方程为 $2c=a$，在 $q_{01}$ 的方程为 $4a=1+a+c+0$，解得 $a=2/5$，$c=1/5$。

从 $p_0$ 向两个相邻中点的单位电导电流之和是 $2(1-a)=6/5$。有限图能量等于 $\sum_x u(x)(L_1u)(x)$（每条边展开一次），自由点电流为零，$q_{12}$ 电位为零，故 $\mathcal E_1=6/5$。乘重标因子得 $E=2$。归一到单位能量后，两指定点的最大平方值差为最小能量的倒数，所以 $R(p_0,q_{12})=1/2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 设 $R=R(x,y)>0$，令 $u=(v_{xy}-v_{xy}(y))/R$。由式（6.4），$u(x)=1$、$u(y)=0$，且 $E(u)=R/R^2=1/R$。对任意竞争函数 $f$，可先减去 $f(p_0)$ 再用 Riesz 等式，它给出 $E(v_{xy},f)=f(x)-f(y)=1$（减常数不改变能量配对）。因此
$$
E(f-u)=E(f)+1/R-2/R=E(f)-1/R\ge0.
$$
若取极小值，差 $f-u$ 的能量为零，所以是常数；它在 $y$ 为零，故 $f=u$。定理 6.5 说 $v_{xy}$ 的最大、最小值分别在 $x,y$ 取得，所以 $0\le u\le1$，且两端值都确实取到。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 对任意 $f\in\mathcal F$ 且 $E(f)\le1$，式（6.2）中的各项非负，故
$$
E(f\circ F_w)\le\rho^{2m}E(f)\le\rho^{2m}.
$$
由定义 6.4，任意有限能量函数 $g$ 满足 $|g(x')-g(y')|^2\le R(x',y')E(g)$：能量为正时除以它的平方根归一化，能量为零时函数为常数。取 $g=f\circ F_w$，便得到 $|f(F_wx')-f(F_wy')|^2\le\rho^{2m}R(x',y')$。对所有 $f$ 取上确界，证明所求。其他胞元的能量非负；为了给一只胞元内的值差作上界，用这一个局部项已经足够。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 设 $e=f-H_m f$。按第五章的构造，$e$ 在 $V_m$ 上为零且 $E(e)=E(f)-E_m(f)$，见式（5.2）。对任意 $x\in K$，选一个含它的 $m$ 级胞元 $K_w$，则 $e(F_wp_0)=0$。应用式（6.1），
$$
|e(x)|\le C_0\rho^m\sqrt{E(e)}=C_0\rho^m\sqrt{E(f)-E_m(f)}.
$$
右端不依赖胞元或所取的角，因此对 $x$ 取上确界即可。若差能量为零，$e$ 常值且在角上为零，公式同样成立。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 取该集合内任意序列 $(f_n)$。由式（6.1）和 $f_n(p_0)=0$，各点的读数绝对值都不超过 $C_0$。在可数的顶点并集上逐点取收敛子列，再作对角选取，得到同一条子列使所有顶点读数收敛。给定 $m$，因 $V_m$ 有限，这条子列的读数在 $V_m$ 上一致 Cauchy。对其中两项 $f_j,f_k$ 和任意含 $x$ 的 $m$ 级胞元，分别用式（6.1）比较 $x$ 与该胞元角点 $F_wp_0$，得
$$
|f_j(x)-f_k(x)|\le2C_0\rho^m+\max_{v\in V_m}|f_j(v)-f_k(v)|.
$$
先取 $m$ 使第一项足够小，再令子列下标足够大，使第二项小。这证明了子列一致 Cauchy，故有连续一致极限 $f$，且 $f(p_0)=0$。对每个固定的 $m$，由有限顶点读数收敛，$E_m(f)=\lim_jE_m(f_j)\le1$。所以 $E(f)\le1$，极限仍属于集合。由于一致范数给出度量，序列紧性即为紧性。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 令 $e=u-H_m u$。由定理 7.5 的证明，$E(e)=E(u,e)=\int e\,d\nu$。当 $\nu$ 支撑于 $V_m$ 时，因 $e|_{V_m}=0$，右端为零；能量为零的常值函数若在 $V_m$ 为零就是零，所以 $u=H_m u$。此时 $\int\psi_{m,x}\,d\nu=\nu(\{x\})$，因为 $\psi_{m,x}|_{V_m}=e_x$。源为 $\delta_{q_{01}}$ 时，按例题 7.4，第一级 $p_0,q_{01},q_{02}$ 的值依次为 $0,9/50,3/50$，其后每块调和。由式（2.1），$p_0q_{01}$ 的中点取这两个端点各乘 $2/5$、对角点乘 $1/5$ 的和，即
$$
\frac{2\cdot 0+2(9/50)+3/50}{5}=\frac{21}{250}.
$$

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 记 $\nu=\nu_1-\nu_2$。若 $\nu$ 支撑于外角，所有 $\mathcal F_0$ 的测试函数对 $\nu$ 积分都为零，两个弱方程相同，故解相同。反过来，若解相同，$\int v\,d\nu=0$ 对所有 $v\in\mathcal F_0$ 成立。对任何在 $V_0$ 上为零的连续 $f$，$H_m f$ 也在 $V_0$ 为零，且有有限能量；由第 5.3 节的一致逼近，$\int f\,d\nu=\lim_m\int H_m f\,d\nu=0$。

对任意连续 $f$，用 $f-H_0 f$ 作上述零边界函数，得 $\int f\,d\nu=\int H_0 f\,d\nu$。写 $h_i=H_0 e_{p_i}$，由线性性，
$$
\int f\,d\nu=\sum_{i=0}^2 f(p_i)\int h_i\,d\nu.
$$
因此 $\nu$ 与 $\sum_i(\int h_i\,d\nu)\delta_{p_i}$ 对所有连续函数积分相同。两有限符号测度相等：对非空闭集 $A$，可用 $\max(1-n\operatorname{dist}(x,A),0)$ 有界逼近其指标，由有限总变差的支配收敛，得到两者在所有闭集上一致；闭集对有限交封闭且生成 Borel 集，故全测度相同。于是 $\nu$ 支撑于 $V_0$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 令 $f(x)=\operatorname{dist}(x,V_0)$，它连续，且 $f(y)>0$。由第 5.3 节，$H_m f\in\mathcal F_0$ 且一致趋于 $f$，因而某个 $H_m f$ 在 $y$ 处有正值。这说明 $v\mapsto v(y)$ 不是 $\mathcal F_0$ 上的零泛函，所以其能量代表 $G_y$ 不为零，$G(y,y)=E(G_y)>0$。

若 $v(y)=1$，则
$$
1=E(G_y,v)\le\sqrt{E(G_y)}\sqrt{E(v)}.
$$
所以 $E(v)\ge1/G(y,y)$；取 $v=G_y/G(y,y)$ 达到该值。对任一外角 $p$，因 $G_y(p)=0$，定义 6.4 对 $G_y$ 的单位能量缩放给出
$$
R(y,p)\ge\frac{|G_y(y)-G_y(p)|^2}{E(G_y)}=G(y,y).
$$
三个角分别应用即可。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 地址决定的点存在且唯一，因为胞元递减、非空紧且直径趋零。这个点是相应胞元的角点 $F_{I_1\cdots I_n}p_0$ 的极限，故是可测随机变量。对固定位置 $x$，每一级至多有两个含 $x$ 的胞元：若它在两个父胞元的共有角，每块各有一个子胞元继续包含它；若只在一个父胞元，则其中的三个子胞元在三个不同的中点两两相接，任何点都不会同时落在三个中。由第一级开始归纳，计数至多为二，所以 $\mu(\{x\})\le2\cdot3^{-n}$ 对任意 $n$ 成立，点质量为零。

条件 $I_1=i$ 时，随机位置的分布是经 $F_i$ 推前的 $\mu$，因为其余地址仍为独立均匀。其他第一位地址至多在共有角落入 $K_i$，这些点无质量。所以 $\mu|_{K_i}=\tfrac13(F_i)_*\mu$，特别地 $\mu(K_i)=1/3$。置换三个外角的等距变换会相应置换每一位地址，而独立均匀地址的律不变，故 $\mu$ 具有该对称性。

记 $h_j=H_0 e_{p_j}$。三个 $h_j$ 之和是 $1$，对称性给出三者对 $\mu$ 的积分均为 $1/3$。对任一新中点 $q_{ij}$，$\psi_{1,q_{ij}}$ 支撑在共有该点的两个一级胞元内；在每块的回缩图上，它是某个 $h_\ell$。故 $\int\psi_{1,q_{ij}}\,d\mu=2(1/3)(1/3)=2/9$。由问题的对称性和定理 7.2 的唯一性，三个新中点电位相同，设为 $a$。每个中点连接两个电位为零的外角和两个同电位的中点，故其 $L_1$ 值为 $2a$。式（7.4）给出 $(5/3)\,2a=2/9$，解得共同电位 $a=1/15$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 因 $\psi_{m,x}$ 非负且和为 $1$，有
$$
\|\nu_m\|_{\mathrm{TV}}
=\sum_{x\in V_m}\left|\int_K\psi_{m,x}\,d\nu\right|
\le\sum_{x\in V_m}\int_K\psi_{m,x}\,d|\nu|
=\|\nu\|_{\mathrm{TV}}.
$$
对任意连续 $f$，由有限和与 $H_m$ 的线性性，
$$
\int_K f\,d\nu_m
=\sum_{x\in V_m}f(x)\int_K\psi_{m,x}\,d\nu
=\int_K H_mf\,d\nu.
$$
第 5.3 节的一致逼近与 $\nu$ 的有限总变差给出所求极限。最后，若 $v\in\mathcal F_0$，则 $H_mv\in\mathcal F_0$；由定理 7.5 使用的正交性，
$$
E(H_m u,v)=E(H_m u,H_m v)=E(u,H_m v)
=\int_K H_m v\,d\nu=\int_K v\,d\nu_m.
$$
$H_m u$ 保留原外角边值，故由唯一性，它是新源 $\nu_m$ 的连续弱解。

</div>


## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** $V_{m+1}$ 是三个 $F_i(V_m)$ 的并。它们两两恰交在一个角点，且三者没有公共点，所以 $v_{m+1}=3v_m-3$，其中 $v_m=|V_m|$、$v_0=3$。改写为 $v_{m+1}-3/2=3(v_m-3/2)$，得 $v_m=(3^{m+1}+3)/2$。外角固定零后，其余顶点仍可独立指定，调和延拓唯一，因此空间维数为 $v_m-3=(3^{m+1}-3)/2$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 取 $v=Gf$，由 Cauchy–Schwarz 和锚定估计，
$$
E(Gf)\le\|f\|_2\|Gf\|_2
\le C_0\|f\|_2\sqrt{E(Gf)}.
$$
若能量正则约去平方根，再用 $\|Gf\|_\infty\le C_0\sqrt{E(Gf)}$；若为零，则 $Gf=0$，同一界也成立。若 $f\ge0$，则源 $f\mu$ 是非负测度，第七章定理 7.2 的比较原理给所有点 $Gf(x)\ge0$。这是保序意义下的正性；而 $\langle f,Gf\rangle_2=E(Gf)\ge0$ 对有正有负的 $f$ 也成立，只是一个二次型不等式，并不声称这时 $Gf$ 逐点非负。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 写 $f_j=\langle f,\phi_j\rangle_2$，则 $Gf=\sum_j \lambda_j^{-1}f_j\phi_j$。从额外项开始的能量平方和为 $\sum_{j>m}\lambda_j|\lambda_j^{-1}f_j|^2=\sum_{j>m}\lambda_j^{-1}|f_j|^2\le\lambda_{m+1}^{-1}\|f\|_2^2$，所以级数也按能量收敛。对余项作锚定的一致范数估计，得所需上界。这里控制的是逐点代表，而不仅是 $L^2$ 的等价类。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 分块调和空间嵌套，且都在 $\mathcal F_0$ 中，所以 $\lambda_j^{(m)}\ge\lambda_j$ 且随 $m$ 不增。设 $W$ 张成前 $j$ 个特征函数，则 $E(u)\le\lambda_j\|u\|_2^2$ 对 $u\in W$ 成立。由 (8.2)，对 $\epsilon_m=C_0\rho^m\sqrt{\lambda_j}$ 有 $\|H_mu-u\|_2\le\epsilon_m\|u\|_2$；充分大时 $\epsilon_m<1$，因此 $H_m$ 在 $W$ 上单射，$H_mW$ 是一个 $j$ 维试探空间。能量正交性又给 $E(H_mu)\le E(u)$。故其最大能量商不超过 $\lambda_j/(1-\epsilon_m)^2$，令 $m\to\infty$ 即得所求收敛。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 原弱式 $E(\phi_j,v)=\lambda_j\langle\phi_j,v\rangle_2$ 乘 $c$ 后右边应按新内积 $d\langle\cdot,\cdot\rangle_2$ 读取，所以新特征值是 $(c/d)\lambda_j$。新单位的特征函数是 $d^{-1/2}\phi_j$，因为两个范数的平方相差 $d$。同样 $(cE)(\widetilde G f,v)=d\langle f,v\rangle_2$ 及旧弱式说明 $\widetilde G f=(d/c)Gf$。能量和质量对时间尺度的作用方向相反。

</div>

<div data-mb-solution="ch08-ex06-answer" data-mb-for="ch08-ex06">

**练习 8.6 解答。** 令 $P=p_{I_1}$。尾地址给出的点 $X'$ 与 $P$ 独立，且 $X'$ 与 $X$ 同分布。按 $F_{I_1}$ 的公式有 $X=(P+X')/2$。所有向量都落在有界三角形内，故均值和协方差存在。取均值得 $\mathbb E X=(\bar p+\mathbb E X)/2$，即 $\mathbb E X=\bar p$。取协方差时交叉项由独立性消失，所以 $\operatorname{Cov}(X)=(\operatorname{Cov}(P)+\operatorname{Cov}(X))/4$，得 $\operatorname{Cov}(X)=\operatorname{Cov}(P)/3$。

令 $X^{(m)}$ 为从第 $m+1$ 个符号开始的尾地址点，则 $X=F_{I_1\cdots I_m}(X^{(m)})$。该仿射映射的线性部分为 $2^{-m}$ 倍恒等映射。因此
$$
X_m-X=2^{-m}(p_0-X^{(m)}),\qquad
\mathbb E X_m-\mathbb E X=2^{-m}(p_0-\bar p).
$$
取 $f(x)=\langle p_0-\bar p,x\rangle$，其求积结果是 $\mathbb E f(X_m)$，而目标积分为 $\mathbb E f(X)$，两者之差恰为 $2^{-m}|p_0-\bar p|^2>0$。这个固定线性函数每一层都保有一项同阶误差。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 在 $K_w$ 上写 $u(x)=b\phi_j(F_w^{-1}x)$，其余处为零。它的 $L^2$ 范数平方是 $b^2 3^{-m}$，选正振幅 $b=3^{m/2}$ 即归一。对任意 $v\in\mathcal F_m^0$，能量配对为 $(5/3)^m b E(\phi_j,v\circ F_w)$，由原弱式等于 $(5/3)^m b\lambda_j\langle\phi_j,v\circ F_w\rangle_2$。全局内积 $\langle u,v\rangle_2$ 则等于 $3^{-m}b\langle\phi_j,v\circ F_w\rangle_2$，故新的弱系数是 $5^m\lambda_j$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 当 $m=1$，$|V_1|-3=3$。在 $\Lambda=5\lambda_1$ 时，(9.3) 的下界给 $N(5\lambda_1)\ge3$，故 $\lambda_3\le5\lambda_1$。对所有 $\Lambda<5\lambda_1$，有 $N(\Lambda/5)=0$，上界给 $N(\Lambda)\le3$，所以 $\lambda_4\ge5\lambda_1$。计数是在同一个 $\Lambda$ 处按重数一次计入特征值，既没有排除 $\lambda_3$ 恰在阈值处，也没有排除 $\lambda_4$ 恰在该处，故只得非严格关系。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 用能量 Parseval，
$$
E(P_t f)=\sum_j\lambda_j e^{-2t\lambda_j}|f_j|^2.
$$
实变量 $x e^{-2t x}$ 在 $x\ge0$ 上的最大值为 $(2et)^{-1}$，所以该和有给定的上界。另一方面 $\|P_t f\|_2^2=\sum_j e^{-2t\lambda_j}|f_j|^2$。在任意 $t_0>0$ 附近对导数项用常数乘 $|f_j|^2$ 作可和控制，即可逐项求导，得到 $-2E(P_t f)$，符号说明总平方温度不会增加。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 去掉头 $k$ 项后，$e^{t\lambda_1}Z(t)-k=\sum_{j>k}e^{-t(\lambda_j-\lambda_1)}$。对固定 $t_0>0$ 与 $t\ge t_0$，各项被 $e^{-t_0(\lambda_j-\lambda_1)}$ 控制，而其和不超过 $e^{t_0\lambda_1}Z(t_0)<\infty$。每一项又趋零，故整和趋零。长时极限只读到第一特征空间的重数；短时 $Z(t)$ 按 $t^{-\alpha}$ 双边有界的增长，反映的是越来越多高频成分的总数。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 命题 9.2 给 $Z_m^0(t)=3^m\sum_j e^{-t5^m\lambda_j}=3^mZ(5^m t)$。再由 (9.3)，逐 $\Lambda$ 有 $0\le N(\Lambda)-N_m^0(\Lambda)\le |V_m|-3$。应用两份谱的 (9.5) 并相减，积分权重 $t e^{-t\Lambda}$ 在 $[0,\infty)$ 的总质量为 $1$，故得到 $0\le Z(t)-Z_m^0(t)\le|V_m|-3$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 边值总和为 $1$，故按例 10.2，通量向量为 $3(2,-1,0)-(1,1,1)=(5,-4,-1)$。总和为零，符合无内点源的平衡式。若给每个边值加 $4$，各边差仍一样，所以通量完全不变。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 定理 10.3 证明中精确的逐层公式是「图通量＝边界通量＋$\int\psi_{m,i}\,d\nu$」。调和 $h$ 的 $\nu=0$，所以每一级均相等，根本不需取极限。对边值 $(1,0,0)$，例 10.2 给 $(2,-1,-1)$；从第零层也可直接看出第一个角有两条值差 $1$ 的边，而其余角各只和第一个角有非零值差。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** G 的零边值使 $E(u,h_i)=0$，故 $\partial_n u(p_i)=-h_i(y)$。对 $p_0,p_1$ 的中点，一级调和延拓取两个端点角值各乘 $2/5$，第三角值乘 $1/5$，所以通量为 $(-2/5,-2/5,-1/5)$。总和为 $-1$，正好补偿符号约定下源 $\delta_y$ 的单位质量；不能在有一份单位源时仍要求边界通量和为零。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 对一级分块调和 $u$，任意测试函数 $v$ 的能量配对只用一级顶点读数，等于 $(5/3)\sum_{xy\text{ 一级边}}(u(x)-u(y))(v(x)-v(y))$，每条无向边计一次。重收集顶点 $v(x)$ 的系数，给 $(5/3)\sum_{z\sim_1 x}(u(x)-u(z))$。$q_{01}$ 有四个相邻点 $p_0,p_1,q_{02},q_{12}$，其系数 $20/3$；这四个点各有一条边接到非零点，系数各为 $-5/3$。其余点没有非零邻点，特别是 $p_2$ 的系数为零。故三个内点 $(q_{01},q_{02},q_{12})$ 上的源系数为 $(20/3,-5/3,-5/3)$，三外角通量为 $(-5/3,-5/3,0)$，六项总和为零，和常数测试相符。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** $v\in\mathcal F_0$ 时 $v(p_0)=0$，故弱方程的右端不变。设原系数为 $c_i$，若把新增点质量记入给定的测度，用 $h_i$ 测试余项，新系数成为 $c_i-a h_i(p_0)=c_i-a\mathbf1_{\{i=0\}}$。图通量只由 $u$ 的顶点读数计算，和如何拆分体源或边界项无关。在定理 10.3 证明中，新增的 $\int\psi_{m,i}\,d(a\delta_{p_0})=a\mathbf1_{\{i=0\}}$ 刚好抵消余项中减少的量，于是图极限仍是原 $c_i$。这正是定理只对不含边界原子的内点测度使用同一名称的原因。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 以 $v=1$ 测试，左边为零、单点源质量为 $1$，所以三角通量和必须为 $-1$。若两个角固定零通量，$p_0$ 的通量只能是 $-1$。给定这组通量，兼容条件成立，定理 11.1 给唯一的均值零解；等价地，在 $\mathcal F$ 上的总右端是 $v\mapsto v(x)-v(p_0)$，其能量代表元减去均值即可。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** $g$ 的边值为零，故 $E(g,h_i)=0$。旋转对称使 $\int h_i\,d\mu$ 对三个 $i$ 都相同，而 $\sum h_i=1$，所以通量各为 $-1/3$。所需调和修正的通量向量为 $(-1,0,0)-(-1/3,-1/3,-1/3)=(-2/3,1/3,1/3)$。对零和边值，例 10.2 的映射就是乘 $3$，故可取 $b=(-2/9,1/9,1/9)$。相应调和函数的均值是 $(b_0+b_1+b_2)/3=0$。将 $g+H_0 b$ 减去其均值（这里等于 $\mu g$），便得到指定通量的唯一均值零解。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 三个试探空间满足 $\mathcal F_0\subset\mathcal F_{p_0}\subset\mathcal F$。对相同的子空间维数取下确界，立刻有 $\lambda_j^N\le\lambda_j^P\le\lambda_j^D$。取前 $j+1$ 个 Neumann 模式的张成空间，只施加一条 $p_0$ 处为零的线性约束，保留至少 $j$ 维，得 $\lambda_j^P\le\lambda_{j+1}^N$。对第二个上界，任选 $\mathcal F_{p_0}$ 中一个 $j+2$ 维空间，再施加 $p_1,p_2$ 处为零的两条约束，所得至少 $j$ 维空间的最大能量比值不超过原空间的最大比值。先用 Dirichlet 变分式，再对原空间取下确界，即得 $\lambda_j^D\le\lambda_{j+2}^P$，无需预先证明 $\lambda_j^P$ 的下确界取到。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 对 $\mu u=0$，展开平方并用 $\mu(K)=1$ 得
$$
\|u\|_2^2=\frac12\iint (u(x)-u(y))^2\,d\mu(x)\,d\mu(y)
\le \frac12 D_R E(u).
$$
最后一步直接使用了电阻的定义。非零均值零函数的能量比值因而至少 $2/D_R$，包括第一非恒定 Neumann 模式，所以 $\lambda_2^N\ge2/D_R$。若只用一致范数上界，则直接给 $\|u\|_2^2\le \|u\|_\infty^2\le D_R E(u)$，只得到 $1/D_R$。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 由三个角置换的对称性，二次型 $E_\mu(b)$ 的矩阵对角项相同、非对角项也相同，所以在零和边值空间上为 $\beta\sum_i b_i^2$。又 $\int H_0 b\,d\mu=(b_0+b_1+b_2)/3=\bar b$，故对任意边值
$$
E_\mu(b)=\bar b^2+\beta\sum_i(b_i-\bar b)^2.
$$
用 $b=(1,-1,0)$，一级胞元的三个参考边值依次为 $(1,0,1/5)$、$(0,-1,-1/5)$、$(1/5,-1/5,0)$。它们的均值平方依次为 $4/25,4/25,0$，去均值的边值平方和为 $14/25,14/25,2/25$。每个胞元的测度是 $1/3$，且调和函数限制后仍是其边值的调和延拓。因此
$$
2\beta=E_\mu(1,-1,0)=8/75+(2/5)\beta ,
$$
得 $\beta=1/15$、$\|h_0-h_1\|_2^2=2/15$。其能量等于零层边平方和 $4+1+1=6$，且均值为零。用 $\operatorname{span}\{1,h_0-h_1\}$ 作定理 11.3 的二维试探空间，常数方向不增加能量并与后者 $L^2$ 正交，最大能量比值是 $6/(2/15)=45$，故 $\lambda_2^N\le45$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 代 $\lambda=0$ 得 $x_a=(a+2b+2c)/5$ 及循环式，这就是对边中点的调和平均。角值 $(1,0,0)$ 给 $(x_a,x_b,x_c)=(1/5,2/5,2/5)$。三个左端 $4x_i-\sum_{j\ne i}x_j$ 分别为 $0,1,1$，恰是右端 $(b+c,a+c,a+b)$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** $D_1=(5-1)(2-1)=4$，公式中的公共项 $2(a+b+c)/4=3/2$。三项分别再加 $1/4,2/4,3/4$，得到 $x_a=7/4,x_b=2,x_c=9/4$。例如 $(4-1)x_a-x_b-x_c=21/4-2-9/4=1=b+c$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 外角为零时，第一级矩阵正是 $5I-\mathbf1\mathbf1^\top$，常数方向的特征值为二且重数一，和为零平面的特征值为五且重数二。由 $R(\lambda)=2$ 得 $(5\pm\sqrt{17})/2$，各重一；由 $R(\lambda)=5$ 得 $(5\pm\sqrt5)/2$，各重二。这四个不同值均不等于 $2,5,6$，所以定理 12.2 可用；它们并不是二级的全部谱。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** $R(\lambda)-6=-(\lambda-2)(\lambda-3)$，根是二、三。三不在例外表中，故细层三和粗层六的重数相同。二处新点矩阵的常数方向已经不能求逆，定理 12.2 不授予在这处传递重数的结论。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** $D_6=4$，所以 $x_a=-(b+c)+(a+b+c)/2=(a-b-c)/2$。在旧点 $a$ 的一只父块中，$x_b+x_c=(b-a-c+c-a-b)/2=-a$；两块贡献共 $-2a$，正等于 $(4-6)a$。因此任意旧点值都自动满足细层旧点方程，新点方程又由延拓满足。外角不施加特征方程，所以任意自由旧点向量均可取。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 从一级二继承两个 $(5\pm\sqrt{17})/2$、各重一；从一级五继承两个 $(5\pm\sqrt5)/2$、各重二。二级新生的五重 $(3+3)/2=3$，六重 $n_1=3$；二不再出现。重数合计 $1+1+2+2+3+3=12=(3^3-3)/2=n_2$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 第三层的二重数零，五重 $(9+3)/2=6$，六重 $n_2=12$。二级旧谱总重数十二，其中六重三，只给新根三的重数三；其余九个计重模式各给两个根，总重十八。故继承重数是 $3+18=21$，加新生的十八即得 $39=n_3$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 重数之和是 $(b_m+3)/2+n_m=2b_m$，总维数是 $n_{m+1}=(9b_m-3)/2$，所以比例 $4b_m/(9b_m-3)$，极限 $4/9$。这里数的是固定尺度有限图新出现的两个数字。连续谱需要重标且不只由某一节有限图的模式构成，这个比例不能直接当作两个固定连续特征值的计数份额。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 非六旧根各给两个子根，和为五；旧六重 $n_{m-1}$，各只给一个三。所以继承部分的总值为 $5(n_m-n_{m-1})+3n_{m-1}=5n_m-2n_{m-1}$。新生部分为 $5(b_m+3)/2+6n_m$。使用 $n_m=(3b_m-3)/2$、$n_{m-1}=(b_m-3)/2$，和为 $18b_m-6=4n_{m+1}$。没有任何贡献来自第 $m+1$ 层的二，因为 $m\ge1$。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** $R(\lambda)-6=(\lambda-2)(3-\lambda)$，后一因子在二处为一。因二级的六重三，可写 $P_2(\mu)=(\mu-6)^3 T(\mu)$ 且 $T(6)\ne0$。将 $P_2(R(\lambda))$ 与 $(2-\lambda)^{-3}$ 合并，得到 $-(3-\lambda)^3T(R(\lambda))$，在二处有限且非零，其他因子也非零。若只把 $R(2)=6$ 当成谱树中的继承关系，会凭空加上三级的三个二特征向量。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 第 $j$ 项与第 $j-1$ 项之差是 $3^{-j}b(5^{j-1}\Lambda)$，故
$$
F(\Lambda)-N(\Lambda)=\sum_{j=1}^{\infty} 3^{-j}b(5^{j-1}\Lambda).
$$
舍去第三项以后的误差为非负，且至多 $3\sum_{j=3}^\infty3^{-j}=1/6$。这里的上界同时适用于全部 $\Lambda$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 对固定 $\Lambda>0$，写 $h=\lfloor\log_5\Lambda\rfloor$；当 $m+h\ge0$，频率计数为
$$
N_{\mathrm{mod}}(5^m\Lambda)=\sum_{j=0}^{m+h}3^j=\frac{3^{m+h+1}-1}{2}.
$$
除以 $3^m$ 后取极限，得到 $F_{\mathrm{mod}}(\Lambda)=3^{h+1}/2$。在 $\Lambda=1$ 恰好纳入一批频率，值为 $3/2$，左极限为 $1/2$，故跳跃大小为一。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** $3^m$ 块胞元内各有 $q$ 条独立形状，重数下界为
$$
\max\{0,\ q3^m-(3^{m+1}-3)/2\}
=\max\{0,\ (q-\tfrac32)3^m+\tfrac32\}.
$$
$q=1$ 时，$m=0$ 有下界一，而 $m=1$ 已降到零，后续也只有零下界。它并未排除某些具体匹配形状存在，只说明这套维数计数不能保证。若 $q\ge2$，除以 $3^m$ 后至少有极限下界 $q-\frac32>0$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** $u+Uu+U^2u=0$，且 $U$ 是实正交算子，$U^2=U^{-1}$，所以 $\langle u,U^2u\rangle=\langle u,Uu\rangle=-\|u\|_2^2/2$。于是 $w=Uu+u/2$ 与 $u$ 正交。其范数平方是 $\|u\|_2^2+\|u\|_2^2/4+\langle u,Uu\rangle=3\|u\|_2^2/4$，故所求单位函数可取 $2w/(\sqrt3\|u\|_2)$。$u,Uu$ 都在同一个特征空间，归一化不改变特征值。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 归一化后的计数与 $P(\log\Lambda)$ 之差的绝对值至多 $(3/2)\Lambda^{-\alpha}$，故它们有相同的上极限和下极限。对任意实 $s$，取 $\Lambda_j=e^s5^j$，后者的值始终为 $P(s)$，且 $\Lambda_j\to\infty$。因此上极限和下极限分别是 $P$ 在一周期内的上、下确界；不必要求轮廓取到它们。定理 14.2 的跳跃保证两确界不同。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 因 $F$ 单调右连续且 $F(0)=0$，有测度 $dF$。对 $e^{-t\Lambda}=\int_\Lambda^\infty t e^{-t y}\,dy$ 用 Tonelli 定理，得到 $Z_F(t)=\int e^{-t\Lambda}\,dF(\Lambda)$。在任一紧的正时间区间内，$\Lambda e^{-t\Lambda}$ 可被一个固定常数倍的较慢指数衰减控制，后者对 $dF$ 可积。因此 $Z_F'(t)=-\int\Lambda e^{-t\Lambda}\,dF(\Lambda)<0$；严格性源自 $dF$ 在正频率有非零质量。微分 $Z_F(5t)=Z_F(t)/3$，给 $Z_F'(5t)=Z_F'(t)/15$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 原热迹是 $\sum_{j\ge0}3^j e^{-t5^j}$。练习 14.2 的轮廓在每个 $5^j$（现取全部整数 $j$）处跳 $3^j$，且在零的右极限为零，因此 $dF_{\mathrm{mod}}$ 由这些原子组成。利用前题的积分表示，领先热迹为 $\sum_{j\in\mathbb Z}3^j e^{-t5^j}$。多出的负指标项之和非负，且不超过 $\sum_{j<0}3^j=1/2$。两端级数绝对收敛，因为负端由几何级数控制，而正端指数衰减盖过 $3^j$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 令 $\omega=2\pi/\ell$。$F$ 的导数等于 $\Lambda^{\alpha-1}[\alpha+\varepsilon(\alpha\cos(\omega\log\Lambda)-\omega\sin(\omega\log\Lambda))]$。故 $|\varepsilon|<\alpha/\sqrt{\alpha^2+\omega^2}$ 足以使它严格为正。由（15.2），
$$
Q(s)=\Gamma(1+\alpha)+\varepsilon\operatorname{Re}\!\left(e^{i\omega s}
      \int_0^\infty e^{-r}r^{\alpha+i\omega}\,dr\right).
$$
若非零 $\varepsilon$ 下正弦、余弦项都消失，则 $Q$ 为常数。定理 15.2 证明中的指数矩唯一性论证并不依赖谱的特殊形状，对这个右连续、有幂增长的 $F$ 也适用。它会推出 $F$ 是单一幂函数，和非恒定的 $P$ 矛盾。因此两系数不可能同为零。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 写 $s=\log(1/t)$。正下界和（15.2）给
$$
\frac{Z(ct)}{Z(t)}
=c^{-\alpha}\frac{Q(s-\log c)}{Q(s)}+o(1).
$$
当 $\log c$ 是周期时，极限就是 $c^{-\alpha}$，特别地 $c=5$ 得 $1/3$。反过来，若有极限，右边的周期比值必恒为某个 $k>0$：对任意 $s_0$，沿 $s=s_0+j\ell$ 都得到同一个极限。因此 $Q(s-j\log c)=k^j Q(s)$。由于 $Q$ 在全轴有统一的正下界和有限上界，$j\to\infty$ 迫使 $k=1$。所以 $\log c$ 是周期（$c=1$ 时当然成立）。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 把 $Z_F-Z$ 按计数差写为 $t\int e^{-t\Lambda}(F-N)(\Lambda)\,d\Lambda$。固定正 $t$ 附近可利用有界计数差对积分内求导，得到
$$
|Z_F'(t)-Z'(t)|
\le B\int_0^\infty e^{-t\Lambda}|1-t\Lambda|\,d\Lambda
=\frac Bt\int_0^\infty e^{-r}|1-r|\,dr=\frac{2B}{et}.
$$
最后两段积分在 $r=1$ 处分开，均为 $1/e$。对 $Z_F(t)=t^{-\alpha}Q(\log(1/t))$ 求导，得到
$$
-t^{\alpha+1}Z'(t)=\alpha Q(\log(1/t))+Q'(\log(1/t))+O(t^\alpha).
$$
领先轮廓的导数项不能省略：它来自对数时间的平移，不是误差。

</div>

## 第十六章

<div data-mb-solution="ch16-sol01" data-mb-for="ch16-ex01">

**解。** 一级胞元各占质量 $1/3$，所以 $A_0 f$ 是常数 $(1-1+2)/3=2/3$，$A_1 f=f$ 几乎处处，且
$$
\|A_1 f\|_2^2=(1^2+(-1)^2+2^2)/3=2,\qquad
\|f-A_0f\|_2^2=2-(2/3)^2=14/9.
$$
函数不能有连续代表：测度限制在每只胞元上仍有全支撑，因此若连续函数在该块几乎处处等于指定常数，就必须在整块等于该常数。在两块的公共角，这要求不同常数相等。因此这里的平均与正交恒等式是合法 $L^2$ 运算，但不能将这个 $f$ 代入有限能量不等式。

</div>

<div data-mb-solution="ch16-sol02" data-mb-for="ch16-ex02">

**解。** 两级细分使质量乘 $3^{-2}$、能量乘 $r^{-2}=(5/3)^2$。所以新形状有 $\|h_2\|_2^2=(1/2)/9=1/18$，$E(h_2)=6(5/3)^2=50/3$。能量商为 $(50/3)/(1/18)=300$。原来能量商为 $12$；能量商不仅看分子变大，还看分母缩小，乘数是 $(5/3)^2\cdot 9=5^2$。

</div>

<div data-mb-solution="ch16-sol03" data-mb-for="ch16-ex03">

**解。** 设 $A=\|h\|_2^2>0,B=\|h\|_1^2>0,H=E(h)>0$。在 $h_m$ 上，左边为 $3^{-m(1+1/q)}A^{1+1/q}$。右边不计候选常数时为
$$
\bigl((5/3)^mH+3^{-m}A\bigr)3^{-2m/q}B^{1/q}.
$$
由 $3^{-m}A\le(5/3)^m A$，二者比至少为固定正数乘 $(3^{1/q}/5)^m$。若 $q=\alpha/2$，有 $3^{1/q}=5^2$，故比值至少按 $5^m$ 增长。若 $q>\alpha$，底数小于 $1$；同一个式子也给比值至多固定常数乘这个幂（在分母只保留 $H$ 项即可）。所以这一族局部形状不能排除较大的 $q$。

</div>

<div data-mb-solution="ch16-sol04" data-mb-for="ch16-ex04">

**解。** 外角全零时尤其有 $f(p_0)=0$。用第六章式（6.1）在整个零级胞元的估计，$|f(x)|\le C_0 E(f)^{1/2}$；积分且 $\mu(K)=1$ 给 $\|f\|_2^2\le C_0^2 E(f)$。于是
$$
\|f\|_2^{2+2/\alpha}\le C_N(1+C_0^2) E(f)\|f\|_1^{2/\alpha}.
$$
没有零边值时，$f=1$ 的两范数都是 $1$，而能量为 $0$，所以纯能量形式不成立。

</div>

<div data-mb-solution="ch16-sol05" data-mb-for="ch16-ex05">

**解。** 分块常数空间随层数嵌套，因此 $A_jA_\ell=A_\ell A_j=A_{\min(j,\ell)}$。于是 $A_{\ell+1}f-A_\ell f$ 与所有 $\ell$ 级分块常数正交；任何更早层的差都属于这个空间。对 $N>m$ 逐层相加并用勾股恒等式，得到
$$
\|A_N f-A_m f\|_2^2=\sum_{j=m}^{N-1}\|A_{j+1}f-A_j f\|_2^2 .
$$
连续函数在各块上的最大振幅随直径 $2^{-N}$ 趋于零，故其 $A_N$ 逼近在 $L^2$ 收敛；再由连续函数在 $L^2$ 稠密及投影范数不超过 $1$，可知对全部 $f\in L^2$ 都有 $A_N f\to f$。取极限即得所求尾和。对有限能量函数，正文的逐块误差估计把左边控制在 $C5^{-m}E(f)$，故同一界也控制整个尾和。

</div>

## 第十七章

<div data-mb-solution="ch17-sol01" data-mb-for="ch17-ex01">

**解。** 在 $\psi_j$ 上测试 Riesz 表示，得 $\langle k_{t/2}(x),\psi_j\rangle_2=e^{-(t/2)\lambda_j^N}\psi_j(x)$，所以 Parseval 的内积形式给所求核展开。对截断后的绝对值尾项，
$$
\begin{aligned}
\sum_{j>N} e^{-t\lambda_j^N}|\psi_j(x)\psi_j(y)|
&\le e^{-(t/2)\lambda_{N+1}^N}
   \sum_{j>N}e^{-(t/2)\lambda_j^N}|\psi_j(x)\psi_j(y)|\\
&\le e^{-(t/2)\lambda_{N+1}^N}\sqrt{p_{t/2}(x,x)p_{t/2}(y,y)} .
\end{aligned}
$$
最后一步对两个加权坐标序列用 Cauchy–Schwarz，平方和由 Parseval 等于相应对角值。对于固定 $t/2>0$，核连续且定义在紧空间上，故右边除指数外一致有界。由于 $\lambda_{N+1}^N\to\infty$，这给一致绝对收敛。

</div>

<div data-mb-solution="ch17-sol02" data-mb-for="ch17-ex02">

**解。** 核展开中第一个特征函数是 $1$，特征值为 $0$，其贡献恰为 $1$。对其余项，若 $t\ge1$，
$$
|p_t(x,y)-1|
\le e^{-(t-1)\lambda_2^N}\sum_{j\ge2}e^{-\lambda_j^N}|\psi_j(x)\psi_j(y)|
\le C e^{-(t-1)\lambda_2^N}.
$$
最后一步用 Cauchy–Schwarz 和 $p_1$ 的有界对角值。第一正频率严格正，一致趋于 $1$。另由 $\int k_{t/2}(x)\,d\mu=1$，对角值在所有时刻都大于等于 $1$，不只在极限如此。

</div>

<div data-mb-solution="ch17-sol03" data-mb-for="ch17-ex03">

**解。** 同胞元的任意两点满足 $R(x,y)\le C_R r^m$，这是把式（16.1）用于单位全局能量函数后取上确界。取 $j$ 使 $C_R r^j\le c_1$；存在这样的固定非负整数，因为 $r<1$。对 $m\ge j$ 取 $t=5^{j-m}$，则 $t^{1-\alpha}=r^{m-j}$，于是
$$
R(x,y)\le C_R r^j r^{m-j}\le c_1 t^{1-\alpha}.
$$
式（17.6）现在给出所求下界。直接令 $j=0$ 需要额外知道 $C_R\le c_1$，目前的估计只给出这些常数为正，并不能保证这个比较。

</div>

<div data-mb-solution="ch17-sol04" data-mb-for="ch17-ex04">

**解。** 对实初值，保正性得 $|P_t^D f|\le P_t^D|f|$。积分后由对称性，
$$
\|P_t^D f\|_1\le \langle P_t^D|f|,1\rangle
=\langle |f|,P_t^D1\rangle\le\|f\|_1.
$$
因此同一 Nash 微分不等式对 $e^{-t}P_t^D f$ 适用，谱仍给连续性与 Riesz 求值，故式（17.3）的上界成立。可是在外角 $p_i$，$P_s^D f(p_i)=0$ 对每个初值都成立，Riesz 向量 $k_s^D(p_i)$ 必为零，因而 $p_t^D(p_i,p_i)=0$。式（17.5）的全点正下界不能照搬。上述推理没有排除与外角保持距离时的下界。

</div>

<div data-mb-solution="ch17-sol05" data-mb-for="ch17-ex05">

**解。** 分成 $\|f\|_2^2=\langle f,P_t f\rangle+\langle f,(I-P_t)f\rangle$ 两项。第一项用热核上界得 $\langle f,P_t f\rangle\le C t^{-\alpha}\|f\|_1^2$（即使 $f$ 有正有负，也可先取绝对值）。第二项由谱及 $1-e^{-t\lambda}\le t\lambda$ 得 $\langle f,(I-P_t)f\rangle\le t E(f)$。代入 $t=5^{-m}$ 即为
$$
\|f\|_2^2\le 5^{-m}E(f)+C 3^m\|f\|_1^2,
$$
恰与分块估计的两项同阶。这个方向没有使用局部下界，只用平滑上界与热演化能量恒等式。

</div>


## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** 平方长度为 $a^2+ab+b^2=((a+b)^2+a^2+b^2)/2$，其值是正整数，故至少一。于是任意两个不同的 $h\mathcal L$ 格点相距至少 $h$。以球内各格点为心放半径 $h/2$ 的开圆盘，它们互不相交并全在以 $x$ 为心、半径 $(\rho+1/2)h$ 的球内。两份面积相比得数目至多 $(2\rho+1)^2$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 令 $h=2^{-m}$。只取第零子胞元的三角形是 $hT$，除距离原点恰为 $h$ 的其他两角外全在开球内。任一不同的小三角为 $h(T+a p_1+b p_2)$，其中 $a,b$ 为非负整数且不全为零，这是相似映射依次迭代的平移公式。该三角的点都可写为 $h[(a+u)p_1+(b+v)p_2]$，$u,v\ge0$。平方长度是 $h^2[(a+u)^2+(a+u)(b+v)+(b+v)^2]$，随两坐标非减且在 $u=v=0$ 时已至少 $h^2$，故这些三角不进入开球。去掉的边界角点质量零，所求质量恰为 $3^{-m}$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** 若 (18.3) 的常数写作 $c_0,C_0$，则
$$
 B_K\bigl(x,(u/C_0)^{1/\beta}\bigr)
 \subset B_R(x,u)
 \subset B_K\bigl(x,(u/c_0)^{1/\beta}\bigr).
$$
对足够小的 $u$，两边半径均不超过一，可以应用 (18.2)。两边质量都与 $u^{d_f/\beta}$ 同阶，故中间球质量也同阶。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** 取含 $x$ 的尺度 $h\asymp r$ 的胞元，用支撑距 $x$ 不超过 $2h<r$ 的平顶函数，能量至多 $C h^{-\beta}\le C' r^{-\beta}$，且分别在 $x,y$ 取一和零；给最小能量的上界。反向对任何候选函数，由电阻定义有 $1=|f(x)-f(y)|^2\le R(x,y)E(f)\le C r^\beta E(f)$，所以 $E(f)\ge C^{-1}r^{-\beta}$。最小值确实取到，可用第六章的电阻表示函数按两端值正规化。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** 设曲线为 $\gamma:[0,1]\to K$、起终点之间欧氏距离 $r>0$。函数 $s\mapsto|\gamma(s)-\gamma(0)|$ 连续，从零到 $r$，为每个 $j$ 取首次达到 $jr/N$ 的时刻 $s_j$；这些时刻严格递增。相邻欧氏点距至少为 $r/N$，因为到固定起点的距离相差 $r/N$。因此电阻分段长度和至少为 $cN(r/N)^\beta=c r^\beta N^{1-\beta}\to\infty$。命题 18.4 控制的是欧氏弧长，而 $\beta<1$ 的电阻距离在小尺度把长度的相对比例放大了。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1** 将总路径按弧长均分，最大一段至多 $Ar/N$。要求它不超过 $\gamma(t/N)^{1/d_w}$，即
$$
 N^{1-1/d_w}\ge (A/\gamma) r/t^{1/d_w}.
$$
因此可以取 $N$ 为常数倍 $(r^{d_w}/t)^{1/(d_w-1)}$ 向上取整、至少一。当 $r/t^{1/d_w}$ 充分小时，第一步本身就在窗口内；当这个比很大时，分段次数正按上述幂次增大。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2** 所需不等式为 $C r^\beta N^{-\beta}\le c t^{1-\alpha}N^{-(1-\alpha)}$。由于 $\beta=d_w(1-\alpha)>1-\alpha$，它等价于
$$
 N^{\beta-(1-\alpha)}\ge(C/c)r^\beta/t^{1-\alpha}.
$$
两边取 $1/(1-\alpha)$ 次幂，得到 $N^{d_w-1}\ge(C/c)^{1/(1-\alpha)}r^{d_w}/t$。再取 $1/(d_w-1)$ 次幂，正是所报分段量级。这个推导要求链已具有 $N^{-\beta}$ 的电阻步距，不能假设电阻空间有欧氏意义下的有限弧长参数。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3** 垫片直径为一，取 $t=1$，(19.3) 给对所有 $x,y$ 的 $p_1(x,y)\ge c e^{-C}=:c_*$。对 $t>1$，半群给
$$
 p_t(x,y)=\int_Kp_1(x,z)p_{t-1}(z,y)\,d\mu(z)\ge c_*\int_Kp_{t-1}(z,y)\,d\mu(z)=c_*.
$$
最后用核对称和质量保持。这个时间段的守恒把短时间统一正值延续下去，不能把短时的幂次因子当作长期衰减预测。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4** 代入后，指数中的非负量为 $t^{(\kappa d_w-1)/(d_w-1)}$。若 $\kappa>1/d_w$，它趋零，若等号则恒为一；这两种情况下指数因子不会把下界压小到零。若 $\kappa<1/d_w$，该量发散，指数因子下界趋零。因为 (19.3) 只是一条单向界，这个判定不单独给出远处的真实衰减率。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5** 设 $s=t/N$。两端积分点各偏离中心至多 $\rho$，于是它们的距离不超过 $\eta s^{1/d_w}/2+2\rho$。取 $\rho\le\eta s^{1/d_w}/4$ 即可；若统一要求球半径不超过一，还可以把常数另缩小。球质量下界是常数乘 $\rho^{d_f}$，采用上述尺度时为常数乘 $s^\alpha$。$N$ 个核给 $s^{-N\alpha}$，$N-1$ 个球给 $s^{(N-1)\alpha}$，剩下 $s^{-\alpha}$。如果每球再减半，使用同样的球质量界会将证明给出的下界多乘 $2^{-d_f(N-1)}$；这是一个每步固定的代价，不改变指数幂次。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1** 左端是 $2\cdot3^{-2}+2\cdot3^{-4}=20/81$，右端加 $1/81$ 得 $21/81$。这个地址前缀左右各选两次，所以
$$
 \mu_p(C_{0202})=(1/4)^2(3/4)^2=9/256.
$$
由引理 20.1，球半径为 $1/81$ 时，对该柱集内任意球心质量都等于 $9/256$，包括区间端点。对数商为 $\log(256/9)/(4\log3)$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2** 前者的零频率是 $1/2$，后者是 $1$。两点的局部维数分别为
$$
 a_{1/4}(1/2)=\frac{\log4}{\log3}-\frac12,\qquad
 a_{1/4}(1)=\frac{\log4}{\log3}.
$$
全零地址是 $0$，对应较大指数。若 $x$ 是交替地址对应的点，则质量比 $\mu_p(B(0,r))/\mu_p(B(x,r))$ 的对数除以 $\log r$ 趋于 $1/2$。因此前者相对于后者趋于零，即 $0$ 处的质量小尺度衰减更快。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3** 写 $d=\log2/\log3$，自然半径上的质量是 $2^{-n}=(3^{-n})^d$。若 $3^{-(n+1)}<r\le3^{-n}$，则 $r^d$ 与 $\mu_{1/2}(B(x,r))$ 均在 $[2^{-(n+1)},2^{-n}]$ 内，前者按半径幂次夹逼，后者由球的包含关系夹逼。故
$$
 \tfrac12 r^d\le\mu_{1/2}(B(x,r))\le 2r^d.
$$
取对数后，多出的有界常数除以 $\log r$ 趋零。这个证明只看地址长度，因为同一长度的所有柱集质量都相同。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4** 两个平方权重分别是 $1/16$ 和 $9/16$，故
$$
 Z_n(2)=(5/8)^n,\qquad
 \tau_{1/4}(2)=\frac{\log(8/5)}{\log3},\qquad
 p_2=\frac{1/16}{(1+9)/16}=\frac1{10}.
$$
平方之前两支的左、右质量比是 $1:3$；平方之后是 $1:9$。归一化不改变这项比值，因此左支的份额下降。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5** 设 $L_m=2^{2^m}$，前 $m-1$ 块的总长度是 $S_{m-1}$。当 $m\ge2$，
$$
 \frac{S_{m-1}}{L_m}\le(m-1)\,2^{2^{m-1}-2^m}
                   =(m-1)\,2^{-2^{m-1}}\longrightarrow0.
$$
若第 $m$ 块全零，块末零频率至少为 $L_m/(S_{m-1}+L_m)\to1$；若全二，块末零频率至多为 $S_{m-1}/(S_{m-1}+L_m)\to0$。当 $p\ne1/2$ 时，(20.3) 在这两列自然半径上的比值分别趋于不同的 $a_p(1)$ 与 $a_p(0)$，所以局部维数不存在；当 $p=1/2$ 时所有柱集质量仅依赖位数，20.3 题的球估计给出局部维数 $\log2/\log3$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1** 定理 21.2 给 $\dim_HE_{1/2}=H(1/2)/\log3=\log2/\log3=\dim_H C$。对 $\mu_p$，零频率几乎处处等于 $p$，所以在 $p\ne1/2$ 时，和全测集 $E_p$ 不相交的 $E_{1/2}$ 必为零测集。Hausdorff 维数看用小集合覆盖所需的代价；$\mu_p$ 的概率看指定的非均匀质量分配。两者不度量同一件事。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2** 由上一题组的计算，$p_2=1/10$，而 $p\ne1/2$ 时 $q\mapsto p_q$ 严格单调，故 $q=2$ 是唯一极小点。代入两项的对数式得
$$
 \begin{aligned}
 2a_{1/4}(1/10)-\tau_{1/4}(2)
 &=\frac{2\log4-(9/5)\log3-\log(8/5)}{\log3}\\
 &=\frac{\log10-(9/10)\log9}{\log3}
  =\frac{H(1/10)}{\log3}.
 \end{aligned}
$$
最后一步用 $H(1/10)=-(1/10)\log(1/10)-(9/10)\log(9/10)$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3** 对正整数集合的每个子集 $S$，令地址的第 $2^j$ 位在 $j\in S$ 时为 $0$，其余所有位为 $2$。在前 $n$ 位中，零的个数不超过 $\lfloor\log_2n\rfloor$，故零频率趋于零。不同的 $S$ 至少在一个可选位置上给出不同数字，而 $C$ 内这样的地址唯一。这样将正整数集合的幂集单射到 $E_0$ 中，证明它不可数。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4** 由推论 21.3，所求最小值由 $E_p$ 达到。$p=1/4$ 时有
$$
 \frac{H(1/4)}{\log3}=\frac{\log4}{\log3}-\frac34,\qquad
 \dim_H C-\frac{H(1/4)}{\log3}=\frac34-\frac{\log2}{\log3}>0.
$$
正号也可由 $2^4<3^3$ 直接验证。若 $p=1/2$，$H(p)=\log2$，每个全质量 Borel 集的维数都等于支集维数，差为零。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5** 写 $m=|w|$，定义 $T_w(x)=\ell_w+3^{-m}x$。这在地址前粘上 $w$，所以它是从 $C$ 到 $C_w$ 的双射。如果原地址前 $n$ 位的零个数是 $k_n$，粘上后的前 $n+m$ 位有 $k(w)+k_n$ 个零。两者零频率之差绝对值至多为 $m/(n+m)$，故频率极限是否存在及其值都不受粘贴影响。于是 $T_w(E_\theta)=E_\theta\cap C_w$。覆盖在 $T_w$ 下将直径乘 $3^{-m}$，逆变换乘 $3^m$，二者不改变 Hausdorff 维数。推理不需要 $\theta$ 位于开区间。

</div>

## 第二十二章

### 累计分叉密度和临界测度

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解 22.1。** 将 $n=5q+r$，$0\le r<5$。每个完整周期恰两次分叉，余下 $r$ 层贡献 $\min(r,2)$，所以
$$
S_n=2q+\min(r,2)=2n/5+O(1).
$$
因此密度趋于 $2/5$，由定理 22.2 三个全局维数都等于
$$
s=\frac{2\log2}{5\log3}.
$$
由于 $S_n-2n/5$ 有界，临界覆盖代价 $2^{S_n}3^{-ns}=2^{S_n-2n/5}$ 从上下由正的常数夹住。按正文 §22.3 的均匀柱集质量估计和覆盖论证，$\mathcal H^s(E_b)$ 有严格正的下界及有限上界。这里不仅知道维数相同，还知道临界代价不会随层数崩到零或无限增大。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解 22.2。** 前 $n$ 个正整数中恰有 $\lfloor\sqrt n\rfloor$ 个完全平方数，故 $S_n=\lfloor\sqrt n\rfloor$，密度趋于零，Hausdorff、下盒和上盒维数都为零。但自由层依然无穷多：任一无限零一序列可以依次指定第 $1^2,2^2,3^2,\ldots$ 层上的允许数字为零或二，其余层填零。此构造是单射，因为若两个序列首次在第 $k$ 个自由层不同，相应点位于不同的第 $k^2$ 层分离柱集。无限零一序列不可数，故集合不可数。均匀分叉概率的每个柱集质量为 $2^{-\lfloor\sqrt n\rfloor}$，趋于零；一单点包含于地址的每个前缀柱集中，故其质量只能为零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解 22.3。** 令 $T_j=\sum_{i=1}^{j}L_i$ 为第 $j$ 块的结束层，$T_0=0$。由 $L_j=2^{2^j}$，
$$
\frac{T_{j-1}}{L_j}\le (j-1)\frac{L_{j-1}}{L_j}
=(j-1)2^{-2^{j-1}}\longrightarrow0.
$$
在奇数 $j$ 处，最后一块全自由，故 $S_{T_j}\ge L_j$，从而 $S_{T_j}/T_j\ge L_j/(T_{j-1}+L_j)\to1$。在偶数 $j$ 处最后一块全强制，故 $S_{T_j}\le T_{j-1}$，比例至多 $T_{j-1}/(T_{j-1}+L_j)\to0$。由于一切累计密度均在零与一之间，其下极限恰为零，上极限恰为一。因此 Hausdorff 与下盒维数都是零，而上盒维数为 $d_0=\log2/\log3$。即使某些阶段几乎像完整 Cantor 集一样，任意稀疏的大尺度子列仍足以降低 Hausdorff 维数。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解 22.4。** 规定 $b_n=S_n-S_{n-1}$。因为 $0<\theta<1$，非取整量 $\theta n$ 每步严格增加却小于一，故取整后的每步增量恰为零或一，并且 $S_0=0$，所以它正是合法分叉序列的累计和。由
$$
-1<S_n-\theta n\le0
$$
可知密度趋于 $\theta$，三个全局维数都为 $s=d_0\theta$。又偏差有界，正文临界测度判据给 $0<\mathcal H^s(E_b)<\infty$。这里可按层精确选择分叉使累计误差不到一次分叉，不要求分叉序列真的具有固定周期；$\theta$ 为无理数时同一构造仍成立。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解 22.5。** 非取整序列的每步差为
$$
\frac12\pm\frac{\sqrt{n+1}-\sqrt n}{4}.
$$
由于 $0<\sqrt{n+1}-\sqrt n\le1$，两个差值都在 $[1/4,3/4]$ 内，故取整后的每步差只能为零或一。从零层的累计值零开始，即构造出两个合法分叉序列。二者密度都趋于一半，所以三个维数皆为 $s=d_0/2$。但是
$$
S_n^- -n/2\to-\infty,\qquad
S_n^+ -n/2\to+\infty.
$$
在负号构造中，临界覆盖代价 $2^{S_n^- -n/2}$ 趋零，故 $\mathcal H^s(E_{b^-})=0$。在正号构造中，若某球半径满足 $3^{-(n+1)}<r\le3^{-n}$，其质量至多
$$
3^{1+s}2^{-(S_n^+-n/2)}r^s .
$$
前面的系数随 $n$ 趋零且与球心无关。因此对于任意 $M>0$，所有足够细的覆盖的球质量均可用 $r^s/M$ 的倍数控制，覆盖代价至少为 $M$ 乘固定的正数。令 $M$ 任意大即可证明 $\mathcal H^s(E_{b^+})=\infty$。密度的一半仅决定指数，正负的次线性偏差却决定临界测度的不同命运。

</div>

## 第二十三章

### 尺度块密度与局部放大

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解 23.1。** 任取起点与长度 $k=7q+r$（$0\le r<7$）。由于序列以七为周期，从任意起点开始的连续七层都恰有两自由层，所以整个块的自由层数为 $2q+c$，其中 $0\le c\le r$。它与 $2k/7=2q+2r/7$ 的差是 $c-2r/7$，绝对值至多七，不依赖起点或长度。故累计密度趋于 $2/7$，而最大与最小块密度也都趋于 $2/7$。由两个定理，Hausdorff、下盒、上盒、Assouad、下维数全部等于 $2d_0/7$。这不是对所有同密度序列都成立，而是使用了周期性给出的统一块误差界。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解 23.2。** 到前 $n$ 层为止，任何已经开始的自由块都满足 $j\le n^{1/3}$，故
$$
0\le S_n\le\sum_{1\le j\le n^{1/3}}j=O(n^{2/3}).
$$
累计密度趋零，所以全局三个维数均为零。对每个长度 $k$，取任意 $j\ge k$ 的自由块，其中有长度 $k$ 的全一子块，因此 $A_k=k$。相邻自由块之间的强制层数为
$$
(j+1)^3-(j^3+j)=3j^2+2j+1,
$$
趋于无限，故每个长度 $k$ 都能找到全零窗口，所以 $B_k=0$。定理 23.2 给 $\dim_A=d_0$、$\dim_L=0$。全局上自由层越来越罕见，但局部一旦进入足够长的自由块，仍可放大出完整分叉的行为。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解 23.3。** 新累计数为 $\widetilde S_n=n-S_n$，由上一题 $\widetilde S_n/n\to1$，故三个全局维数都为 $d_0$。任一长度 $k$ 的新窗口计数为
$$
k-(S_{n+k}-S_n),
$$
所以新最大块数 $\widetilde A_k=k-B_k=k$，新最小块数 $\widetilde B_k=k-A_k=0$。于是 $\dim_A=d_0$，而 $\dim_L=0$。主时间线上几乎全部层都自由，使 Hausdorff 维数达到完整三分 Cantor 集的大小；不过原来稀少而很长的自由块变成了越来越长的强制块，任何正的局部下维数指数都会在这些窗口失败。所以二者所衡量的是不同尺度条件，没有矛盾。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解 23.4。** 记误差 $e_n=S_n-\theta n$，则
$$
S_{n+k}-S_n=\theta k+(e_{n+k}-e_n),
\qquad |e_{n+k}-e_n|\le2C.
$$
因此所有累计与窗口的平均密度均趋于 $\theta$，而且窗口收敛对起点一致；两章维数公式给全部五种维数为 $s=d_0\theta$。

对球质量，令 $3^{-(n+1)}<r\le3^{-n}$。球最多相交三个第 $n$ 层柱集，因此
$$
\mu(B(x,r))\le3\,2^{-S_n}
\le3^{1+s}2^C r^s .
$$
另一方面包含 $x$ 的第 $n+1$ 层柱集直径至多 $3^{-(n+1)}<r$，完全在球内，故
$$
\mu(B(x,r))\ge2^{-S_{n+1}}
\ge 2^{-C}3^{-(n+1)s}
\ge 2^{-C}3^{-s}r^s .
$$
上下界的常数不依赖 $x,r$，也适用于 $n=0$ 的大尺度。这是均匀幂次球质量的一个显式例子，常称为 Ahlfors 正则的质量估计。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解 23.5。** 对每个长度 $n$，取块起点零，就有 $B_n\le S_n\le A_n$。两侧比值分别趋于 $b_*,a$，故
$$
b_*\le\liminf_{n\to\infty}S_n/n
\le\limsup_{n\to\infty}S_n/n\le a.
$$
乘 $d_0$ 并代入两章的精确公式即给全部所需不等式。正文 §23.4 的构造是在奇层自由、偶层强制的底稿中，于第 $j^3$ 层插入长 $j$ 的全自由或全强制块，且两种各出现任意长的块。到前 $n$ 层改变的密度是 $O(n^{-1/3})$，因此 Hausdorff、下盒、上盒维数同为 $d_0/2$；两种任意长的纯块又强制 $A_k=k,B_k=0$，所以 $\dim_L=0,\dim_A=d_0$。它恰实现所需的严格不等式
$$
0<d_0/2=d_0/2=d_0/2<d_0.
$$
其中相等的三个数对应三种全局维数，最左和最右分别对应下维数与 Assouad 维数。

</div>

## 第二十四章　有限状态图导向 Cantor 集的维数与路径计数

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

特征方程为 $\lambda^2-\lambda-1=0$，正 Perron 根 $\rho=(1+\sqrt5)/2$。取 $v=(\rho,1)^\mathsf T$，则 $Av=(\rho+1,\rho)^\mathsf T=\rho v$，确为正本征向量。等收缩比维数公式给出

$$
s=\frac{\log((1+\sqrt5)/2)}{\log3}.
$$

所有两个起点的 Hausdorff 和盒维数均为这个值。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

从 $(P_1(0),P_2(0))=(1,1)$ 开始，每步用 $A$ 左乘。依次得到

$$
(1,1),\ (2,1),\ (3,2),\ (5,3),\ (8,5).
$$

从第一状态出发的路径数为 $1,2,3,5,8$。其增长率为黄金比 $\rho<2$，因为走到第二状态后下一步只有一个可选边，而不能任意二选一。粗界 $2^n$ 是合法上界，却未反映状态约束。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

使用 $v_1=\rho,v_2=1$，有

$$
p_{1\to1}=1/\rho,\qquad p_{1\to2}=1/\rho^2,\qquad
p_{2\to1}=1.
$$

前两个概率和为一，由 $\rho^2=\rho+1$ 可验。路径 $1\to2\to1$ 的概率为 $\rho^{-2}\cdot1=\rho^{-2}$。柱质量公式给 $v_1/(\rho^2 v_1)=\rho^{-2}$，吻合。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

矩阵平方为 $2\operatorname{Id}$，本征值为 $\sqrt2,-\sqrt2$，Perron 根 $\rho=\sqrt2$，可取正本征向量 $(\sqrt2,1)^\mathsf T$。维数为 $\log\sqrt2/\log4=1/4$。虽归一化矩阵幂在偶数奇数之间会交替，但逐坐标有 $v/v_+\le\mathbf1\le v/v_-$，乘非负矩阵幂仍给出路径数的上下界常数倍 $\rho^n$。这一证明不需要幂的收敛，因此周期不构成障碍。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

每个状态只有一条出边，所以从给定起点只存在一条无限路径；它的嵌套柱区间长度为 $r^n\to0$，故极限集只有唯一一点。邻接矩阵每行和为一，$A\mathbf1=\mathbf1$，正本征向量说明 Perron 根为一，公式给 $s=\log1/\log(1/r)=0$。单点的 Hausdorff 零维测度按定义等于一，符合 $0<\mathcal H^0<\infty$ 的陈述。

</div>

## 第二十五章　非等比图导向分形的加权压力与停止柱

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

加权矩阵是单标量 $M(s)=3^{-s}+9^{-s}$，临界方程 $3^{-s}+9^{-s}=1$。令 $x=3^{-s}$，则 $x+x^2=1$，唯一正根 $x=(\sqrt5-1)/2$。几何维数为

$$
s_*=\frac{\log((1+\sqrt5)/2)}{\log3}.
$$

正本征向量可取一，所以两条边的概率分别为 $x,x^2$，它们依临界方程相加为一。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

写 $x=3^{-s_*}$，$x+x^2=1$。取 $v=(x,x^2)^\mathsf T$，因矩阵第一行相乘得到 $x(x+x^2)=x$，第二行得到 $x^2(x+x^2)=x^2$，确有 $M(s_*)v=v$。四条边的概率分别为

$$
p_{11}=x,\quad p_{12}=x^2,\qquad
p_{21}=x,\quad p_{22}=x^2.
$$

例如 $p_{21}=x^2 v_1/v_2=x$。由 $x+x^2=1$，两行出边概率分别归一。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

此时 $M(s)=\begin{pmatrix}x&x^2\\x^2&0\end{pmatrix}$，令特征值为一，得

$$
\det(\operatorname{Id}-M(s))=1-x-x^4=0.
$$

函数 $x+x^4$ 在 $[0,1]$ 严格增长，从零到二，所以有唯一根 $x_*\in(0,1)$。在此根处，向量 $(1,x_*^2)^\mathsf T$ 严格为正且是特征值一的本征向量，故由 Perron 性质一确为谱半径，根的确是临界值。代入 $x=1/2$ 时 $x+x^4=1/2+1/16=9/16<1$，所以 $x_*>1/2$。因 $s_*=-\log x_*/\log3$，得 $s_*<\log2/\log3$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

由粗夹界

$$
\frac{\log2}{\log9}\le s_*\le\frac{\log2}{\log3}.
$$

用谱半径二作为整体路径增长率并假定所有收缩比都是 $1/3$，等价于将加权矩阵上界取为 $3^{-s}A$。实际某些收缩比可能更小，从而真实谱半径不超过这个上界；临界根可以提前到达。因此只按较大收缩比处理给的是上界，而非一般的精确维数。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

按停止规则，父柱长度大于 $\varepsilon$，最后一步比例不小于 $1/5$，所以每个停止柱长度 $r_w$ 满足

$$
\frac1{100}<r_w\le\frac1{20}.
$$

Perron 向量全相等时每柱质量正好为 $r_w^{1/2}$，故它大于 $1/10$ 而不超过 $1/\sqrt{20}$。全部停止柱概率总和为一，若柱数为 $M$，便有 $M/\sqrt{20}\ge1$、$M/10<1$，即 $\sqrt{20}\le M<10$。作为整数，柱数至少五、至多九。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** $\alpha=1/2$、$M=2$、$N=5$。所以 $W_2=5\cdot2=10$，$W_3=5\cdot2^2=20$，$W_4=5^2\cdot2^2=100$。盒维数是 $\log_3 2+\log_9(5/2)=\tfrac12\log_3 10$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 这里 $\ell(k)=\lfloor k/2\rfloor$，$W_k=8^\ell2^{k-\ell}=2^{k+2\ell}$。偶数 $k$ 得 $2^{2k}$，奇数 $k$ 得 $2^{2k-1}$；相差一个常因子而不是不同指数，除以 $k\log 2$ 取对数极限都为 $2$。事实上编码像是整张单位方纸。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** $M=1$、$N=r$，(26.2) 给出 $\dim_{\rm B}K=\log r/\log n$。若唯一列号为 $i$，所有点的横坐标都是 $\sum_{j\ge1}i/m^j=i/(m-1)$；于是地毯是这条竖线上的一个允许行数字集，横向没有选择。$r=1$ 时它缩成一个点，公式给出零。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 级别 $k=2$ 有 $\ell=1$，只记录第一格的行号。在第一格为 $(0,0)$ 时，第二步列取 $0,1$ 得左下角 $(0,0),(1/4,0)$；在第一格为 $(0,1)$ 时得 $(0,1/4),(1/4,1/4)$；在第一格为 $(1,1)$ 时得 $(1/2,1/4),(3/4,1/4)$。每个矩形边长都是 $1/4$。贴边只会让一个见证点落到相邻数块里；半径 $1/4$ 的球仍只触及固定数目的格矩形，覆盖数下界至多损失常倍。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 两者 $N=6$。两列版本的盒维数是 $\log_3 2+\log_9 3=\log_3 2+1/2$；三列版本为 $1+\log_9 2=1+\frac12\log_3 2$。后者比前者大 $\frac12(1-\log_3 2)>0$。所以同样总格数，若更多非空列参与，等尺度覆盖数可以变大。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 分列的幂权是 $1^{1/2},4^{1/2}$，所以列概率是 $(1/3,2/3)$。单格列的格质量为 $1/3$；四格列的每格质量为 $(2/3)/4=1/6$。后一列得到 $2/3$ 而非 $4/5$。Hausdorff 维数 $\log_3(1+2)=1$，盒维数 $\tfrac12\log_3 10>1$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 各列等概率，每列内也等概率，故 $\mu(Q_k)=M^{-k}r^{-\ell(k)}$。用 $m^{-ks_*}=M^{-k}r^{-\alpha k}$，二者之比是 $r^{\alpha k-\ell(k)}\in[1,r]$。任意小球都是某级柱集，因而质量被半径的 $s_*$ 次幂的固定倍数控制，质量分布法给 $\mathcal H^{s_*}(\Sigma)>0$。另一方面用整层柱集覆盖，总代价至多
$$
M^k r^{\ell(k)}m^{-ks_*}=r^{\ell(k)-\alpha k}\le1.
$$
令 $k\to\infty$ 得到有限性。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 此时 $q=(1/5,4/5)$，列内条件分布仍均匀，$\alpha=1/2$。分子为 $H(q)+(2/5)\log4=\log5-(2/5)\log4$，故局部指数是它除以 $\log2$。最优列分布应为 $p=(1/3,2/3)$，指数 $\log_2 3$；上节给出的相对熵差在 $q\ne p$ 时严格为正，故等概率选格的指数严格偏低。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 取 $k=2\cdot4^r$，到 $k$ 为止的一共有 $\sum_{j=0}^r4^j=(4^{r+1}-1)/3$ 个一，而到 $k/2=4^r$ 为止只有 $(4^r-1)/3$ 个一，故 $A_k\to2/3$、$A_{k/2}\to1/3$。取 $k=4^{r+1}$，一的总数与前一种 $k$ 相同，平均趋于 $1/3$；但 $k/2=2\cdot4^r$ 的平均趋于 $2/3$。所以差值沿两条子列分别趋于 $1/3$ 和 $-1/3$，后一条已否定用 $\liminf$ 的版本。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 两种分配的 $(M,N)$ 都是 $(2,6)$，盒维数一样。Hausdorff 维数的对数内分别为 $1+\sqrt5$ 与 $2\sqrt3$。因 $(1+\sqrt5)^2=6+2\sqrt5<12=(2\sqrt3)^2$，第一种维数更低；第二种的等列格数恰使 Jensen 等号成立，Hausdorff 维数达到其盒维数。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** $M=2,N=5,\alpha=1/2$，故 $a=\ell(4)=2$。若 $l=6$，则 $b=3,\gamma=0$，只补第 $3$ 层的行号，后裔数为 $2^2\cdot4=16$。若 $l=10$，则 $b=5,\gamma=1$，在老列上补第 $3,4$ 层的行号，第 $5$ 层两种数字一起选，其余新层只选列。后裔数为 $2^6(5/2)\cdot4\cdot1=640$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 每段中凡有新的行号，就有 $s$ 种选择，包括新选列的层；新的列号有 $M$ 种。所以每个窗口的后裔数都是 $M^{l-k}s^{b-a}$，只依赖两级，不依赖窗口。上下两个局部指数都为 $\log M/\log m+\log s/\log n$；全局盒公式里 $N/M=s$，也完全一样。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 由 $l\le(k+k/\alpha)/2$ 得 $\ell(l)\le\alpha l\le(1+\alpha)k/2<k$；同时 $l-k=(\alpha^{-1}-1)k/2+O(1)\to\infty$，故比值 $m^{l-k}$ 可以任意大。在此区间里补的每个行号都落入已固定列号，故全取最密或最疏列分别达到两界。若 $l-k$ 有界，换一个指数产生的比例至多常倍，不能排除它仍是统一覆盖指数。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 上局部维数为 $\log_3 2+\log_9 4=2\log_3 2$，下局部维数为 $\log_3 2+\log_9 1=\log_3 2$。盒维数是 $\log_3 2+\log_9(5/2)$，故介于两者之间且两侧均为严格不等。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 唯一列号不提供选择。粗窗口已冻结 $\ell(k)$ 个行号，细窗口恰再冻结 $\ell(l)-\ell(k)$ 个，每个新行位置可取 $r_0$ 种。因此后裔数是 $r_0^{\ell(l)-\ell(k)}$，两局部指数均为 $\log r_0/\log n$，这也包括 $r_0=1$ 的单点。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 列 $0,2$ 之间空一列，第二列的相邻允许行间隔二，第一列只有一行，所以满足分离条件。由第 28 章，上下局部维数分别是 $2\log_3 2$、$\log_3 2$；由第 26、27 章，盒维数是 $\tfrac12\log_3 10$，Hausdorff 维数是 $\log_3(1+\sqrt4)=1$。双 Lipschitz 对应保证这里的两个局部维数也成立于欧氏图形。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** $\alpha=1/2$，故 $1/4$ 位于平台之前。式 (29.1) 的系数 $\vartheta(1-\alpha)/(1-\vartheta)=1/6$，上谱为 $\tfrac12\log_3 10+\tfrac16\log_3(8/5)$，下谱为 $\tfrac12\log_3 10+\tfrac16\log_3(2/5)$。两列格数不等，所以两个谱值都未到达相应平台。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 当 $\vartheta=3/4$ 时，$b=\ell(l)=\alpha k/\vartheta+O(1)=(2/3)k+O(1)$，最终小于 $k$。所以细窗口需补的行号全部属于粗窗口已固定的列，不再出现同时开放新行和新列的阶段；可以一直选最大列或最小列。于是上下指数就是第 28 章的极端列公式，即分别为 $2\log_3 2$ 和 $\log_3 2$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 令列号依次为 $1,0,0,\ldots$ 与 $0,1,1,\ldots$，行号均为零。两种二进制展开都给 $x=1/2$，故都编码为 $(1/2,0)$。但序列在第一级就分开，距离为正。列号 $0,1$ 之间没有空档，当位差正能被所有后续位抵消，所以双 Lipschitz 的下界证明在这里失效。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 第一段的混合系数 $\vartheta(1-\alpha)/(1-\vartheta)$ 在 $\vartheta=\alpha$ 等于 $\alpha$，代回恰得到平台公式；在 $\vartheta\downarrow0$ 时系数趋零，回到 $s_{\rm B}$。若 $N_+=N_-$，两种极端与平均同值，整谱恒定；反之，只要列格数不全相同，严格有 $N_-<N/M<N_+$，所以两谱在临界点之前各有非零变化。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** $a=(1/4)^2+(3/4)^2=5/8$，$d_2=\log(8/5)/\log3$，且 $1/27=3^{-3}$，故近距离概率为 $a^3=125/512$。恰共有前三位还要第四位分歧，概率为 $(1-a)a^3=375/4096$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** $a=p\cdot p+(1-p)(1-p)$ 是两个权重由其本身加权的平均，故不超过 $p_{\max}$；而 $a=1/2+2(p-1/2)^2\ge1/2$。取倒数、再取对数，给所需两边。上界当且仅当 $p=1/2$，这时两个不等式同时取等。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 首位不同，两点距离至少 $1/3$，不能贡献 $0<r\le1/3$ 的开距离事件。首位相同的概率为 $a$，条件距离是两个新的独立样本距离除以三，所以 $C(r)=a C(3r)$。迭代得 $C(3^{-k})=a^k C(1)$；距离等于一的两个端点事件概率零，$C(1)=1$。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 设 $u=a3^s\ne1$，则
$$
I_{s,n}=(1-a)B_s\,\frac{1-u^n}{1-u}+u^n .
$$
若 $s>d_2$，$u>1$，除以 $u^n$ 后第一项趋于 $(1-a)B_s/(u-1)$，加上尾项的一，极限为 $1+(1-a)B_s/(u-1)$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 共有 $k$ 位时，两点在长度 $\rho^k$ 的父区间中，但处在分开的两端，中间空隙 $(1-2\rho)\rho^k$。故 $|X-Y|^{-s}$ 在该事件上介于 $\rho^{-ks}$ 与 $(1-2\rho)^{-s}\rho^{-ks}$。乘上共有位数概率 $(1-a)a^k$ 后求和，有限当且仅当 $a\rho^{-s}<1$，即 $s<\log(1/a)/\log(1/\rho)$；等号时正下界的层和发散。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 两样本都等于零，故 $D(h)=\mathbb E(h-|X-Y|)_+=h$。减去光滑背景的平移差只在范数上产生 $O(h)$，不改变主阶 $\sqrt h$，所以 (31.4) 的小尺度积分比较于 $\int_0^1h^{-2s}dh$，有限恰在 $s<1/2$。Cantor 测度的 $d_2>0$，平方误差阶从 $h$ 提高到 $h^{1+d_2}$，阈值因此更高。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** $a=1/2$，所以 $D(1)=3/5$，用 (31.2) 得 $D(1/9)=(1/6)^2(3/5)=1/60$。阈值为 $\tfrac12(1+\log 2/\log3)$，严格小于才属于相应的 $H^s$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** $a=5/8$，所以 $D(1)=(13/8)/(19/8)=13/19$，$D(3^{-k})=(13/19)(5/24)^k$。等权情形的倍率 $1/6$ 小于 $5/24$，因此等权时误差随分辨率提高而消失得更快。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 在足够小的正平移上，$\|\Delta_h f\|_2^2$ 被两个正的常数倍 $h^{1+d_2}$ 夹住；而 $2s=1+d_2$，所以积分密度被两个相应常数倍 $1/h$ 夹住。截断积分介于两个常数倍 $\log h_0+N\log3$ 之间，故随 $N$ 线性增长，也就是随截断尺度倒数对数增长。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** $H-\widetilde H$ 光滑紧支撑，平移差范数至多 $|h|\|(H-\widetilde H)'\|_2$；大平移再用两倍函数范数作界，故它属于每个 $0<s<1$ 的 $H^s$。加减它不改变成员资格。反之，未减背景的 $F$ 在半条实线上恒为一，已经不是实线的 $L^2$ 函数，更不可能是定义 (31.4) 中的 $H^s$ 成员。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 闭球是与 $x$ 的前 $n$ 位完全相同的柱，质量 $2^{-n}$。再从其中除去还和 $x$ 的下一位相同的子柱，剩下与 $x$ 恰共享 $n$ 位的球壳，质量 $2^{-n-1}$。若 $x,y$ 在同一长度 $j$ 的柱、$y,z$ 在同一长度 $k$ 的柱，那么三者至少同属长度 $\min(j,k)$ 的柱；转换成距离给 $d(x,z)\le\max(d(x,y),d(y,z))$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** $\alpha=1$ 时 $q=2$，故 $\lambda_n=\tfrac32\,2^n-\tfrac12$；$\alpha=2$ 时 $q=4$，故 $\lambda_n=\tfrac76\,4^n-\tfrac16$。两者在 $n=0$ 都为一；一般 (32.2) 的远层和在 $n=0$ 为空，局部分叉贡献为 $q^0=1$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 只有一个点在该柱内、另一个在外时才贡献；双积分两种顺序抵消前面的二分之一。对于柱内的 $x$，外部正是 $m<k$ 的球壳，故能量为 $2^{-k-1}\sum_{m<k}q^m$。Haar 展开中除常数外，只有该柱的祖先 $w$（长度 $0,\ldots,k-1$）有非零系数，绝对值为 $2^{|w|/2-k}$；其它柱要么不相交，要么位于该柱内而均值为零。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 第 $j$ 位的符号函数在长度 $j-1$ 的所有柱上恰属于 Haar 第 $j-1$ 层，并有 $L^2$ 范数一；不同 $j$ 互相正交。因此能量是 $\sum_j\lambda_{j-1}|c_j|^2$，收敛当且仅当 $\sum_j2^{\alpha j}|c_j|^2$ 收敛。代入几何系数，要求 $\alpha-2\beta<0$，即 $\beta>\alpha/2$；等号时每项同阶而发散。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 阈值以下共有 $1+2+\cdots+2^n=2^{n+1}-1$ 个正谱计数。因为 $\lambda_n\asymp q^n=2^{\alpha n}$，并且相邻两特征值保持有界的乘法比，$N(\Lambda)\asymp\Lambda^{1/\alpha}$。这给幂阶，不能直接把阶跃计数写成一个无振荡的精确常数倍。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 三式依次为 $1-a_0$，$1+a_0-2a_1$，以及 $1+a_0+2a_1-4a_2$。它们分别是 $w_0$、$w_0+2w_1$、$w_0+2w_1+4w_2$，各概率权重非负，故有负号的代数表达并不会让热核变负。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 望远镜求和给 $\mathbb P(N_t\ge n)=\sum_{j\ge n}(a_{j-1}(t)-a_j(t))=a_{n-1}(t)$。独立的两次采样算子复合时，前缀平均满足 $E_iE_j=E_{\min(i,j)}$，因为先保留两段前缀中的较短者已忘掉其余信息。因此有效深度是独立 $N_s,N_t$ 的较小值；它在 $n$ 以上的尾概率为 $a_{n-1}(s)a_{n-1}(t)=a_{n-1}(s+t)$，恰是 $N_{s+t}$ 的分布。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 这里 $q=2$、$\lambda_0=1,\lambda_1=5/2$。代入 $p_t=1+e^{-t}-2e^{-5t/2}$，得到 $p_t=4t-\tfrac{23}{4}t^2+O(t^3)$。距离是 $1/2$，所以核值 $d^{-1-\alpha}=(1/2)^{-2}=4$，与一次项一致。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 写 $\lambda_n=cq^n-b$、$b=1/[2(q-1)]$，并在对角线和式里换 $j=n-N$。由于 $q^{N/\alpha}=2^N$，结果为
$$
s^{1/\alpha}e^{b t_N}\sum_{j\ge-N}2^j e^{-csq^j}.
$$
负方向尾可由 $\sum_{j<0}2^j$ 控制，正方向由超指数项保证收敛，故可令 $N\to\infty$。将 $s$ 换成 $qs$ 时，在和式中平移 $j$ 一位，因 $q^{1/\alpha}=2$ 正与这一位的 $2$ 抵消，故 $\Phi(qs)=\Phi(s)$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 令 $R=t^{1/\alpha}$，选整数 $k$ 使 $2^{-k}\le R<2^{-k+1}$。所取闭球是长度 $k$ 的柱，质量 $2^{-k}>R/2$。在这个球内，$d(x,y)\le R$，故 $t\,d(x,y)^{-1-\alpha}\ge tR^{-1-\alpha}=t^{-1/\alpha}$，下界 (33.4) 使核至少为 $c\,t^{-1/\alpha}$；对角线亦然。积上球质量，概率至少为 $c/2$。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** $q=2$ 时 $\lambda_n=(3\cdot2^n-1)/2$，所以
$$
K_N=1+\sum_{n<N}\frac{2^{n+1}}{3\cdot2^n+1}.
$$
被加项趋于 $2/3$，由 Cesàro 平均得 $K_N/N\to2/3$，因此 $K_N^{-1}\sim3/(2N)$。临界点容量为零，但不再是随深度指数衰减。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 因 $\lambda_n\ge4^n$，有 $2^n/(1+\lambda_n)\le2^{-n}$。故 $K_\infty\le1+\sum_{n\ge0}2^{-n}=3$，同时 $K_\infty\ge1$。尾部 $K_\infty-K_N\le\sum_{n\ge N}2^{-n}=2^{1-N}$，于是点容量至少 $1/3$ 为正；柱极小者的评价代表以指数速度在平方能量范数意义下逼近点代表。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** $\lambda_0=1$，所以 $K_1=1+1/2=3/2$，容量为 $2/3$。唯一第零层 Haar 波形在两个半空间分别取正负一。$k_1(\cdot,x)$ 在包含 $x$ 的半柱上取 $3/2$，在另一半上取 $1/2$；故极小者 $k_1/K_1$ 在两柱分别取一、$1/3$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 从 $R_m-R_{m+1}$ 的级数中消去全部 $n>m+1$ 的项，得到 $4\cdot2^m(1/\lambda_m-1/\lambda_{m+1})>0$。若 $x,z$ 的共有前缀有 $i$ 位、$z,y$ 有 $j$ 位，则 $x,y$ 至少共有 $\min(i,j)$ 位；因 $m\mapsto R_m$ 严格递减，得 $R(x,y)\le\max(R(x,z),R(z,y))$，同点情形也直接成立。一般 Hilbert 空间距离的平方甚至不一定满足普通三角不等式，这里的强三角性来自前缀和该模型中严格单调的谱公式。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 对共有前缀长度 $m$ 固定的异点，取深度 $M>m$：
$$
g_M=\sum_{|w|<M}\frac{h_w(x)-h_w(y)}{\lambda_{|w|}}h_w.
$$
它的能量等于 $\mathcal E(g_M)=R^{(M)}$，即 (34.4) 截断到 $n<M$ 的值；而点差 $g_M(x)-g_M(y)$ 也等于 $R^{(M)}$。由于 $\alpha\le1$，其尾和发散。取 $f_M=g_M/\sqrt{R^{(M)}}$，便有能量一，而 $|f_M(x)-f_M(y)|=\sqrt{R^{(M)}}\to\infty$。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 常载荷的自由预解是常函数一，它与每个细层 Haar 波形均正交，故 (35.2) 的末项为零；又 $\langle1,k_N\rangle_2=1$。因此 $R_{1,N}1=1-k_N/K_N$，总积分为 $1-1/K_N$。在 $N=1$ 时，由练习 34.3，$k_1$ 两块的值为 $3/2,1/2$，所以目标柱上预解为零，另一柱为 $2/3$；总积分是 $1/3$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** $R_{1,x}-R_1$ 是将 $g$ 送到 $-k_x\langle g,k_x\rangle_2/K_\infty$ 的秩一算子，其二次型为 $-|\langle g,k_x\rangle_2|^2/K_\infty$，是负半定的。由 Cauchy–Schwarz，算子范数为 $\|k_x\|_2^2/K_\infty$，取 $g=k_x/\|k_x\|_2$ 即达。评价代表给 $k_x(x)=K_\infty$，也给 $(R_1 g)(x)=\langle g,k_x\rangle_2$，故 (35.3) 在 $x$ 处恰为零。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 记该波形为 $h_w$，其自由预解为 $h_w/(1+\lambda_n)$。$k_N$ 只含粗层，所以载荷与其正交，不论支撑在哪一柱内，$u_N^{\rm av}$ 都仍是自由预解。若 $w$ 延伸目标前缀 $x|N$，则完整钉柱要删除这个波形，$R_{1,N}g=0$；若支撑在目标柱之外，完整约束也不影响它。前一种波形虽然在整块目标柱内平均为零，却未在该块内恒为零，所以平均约束确实无法清掉这类振荡。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** $\lambda_n\asymp2^n$ 使 $J_N$ 的加项至多为常数倍 $2^{-n}$，故它收敛到正有限的 $J_\infty$；练习 34.1 给 $K_N\sim(2/3)N$。平均修正的 $L^2$ 范数是 $J_N/K_N\asymp N^{-1}$，细层删除的范数是 $(1+\lambda_N)^{-1}\asymp2^{-N}$。因两个修正正交，完整差的范数为两者最大值，仍为 $N^{-1}$ 阶。而从 $L^2$ 到能量空间的范数为其平方根，故为 $N^{-1/2}$ 阶。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 现在 $\lambda_n\asymp2^{n/2}$，所以 $J_N$ 每项与一同阶，$J_N\asymp N$；$K_N$ 每项与 $2^{n/2}$ 同阶，故 $K_N\asymp 2^{N/2}$。平均修正的范数为 $N2^{-N/2}$ 阶，而细项删除的范数为 $2^{-N/2}$ 阶，因此完整预解差的 $L^2$ 范数为 $N2^{-N/2}$ 阶，仍趋零。这里发生的是评价代表的 $L^2$ 平方范数由有界变为逐层累加发散的临界；到 $\alpha=1$ 才是 $K_N$ 由发散穿过到有限进而点容量变正的临界，两者使用的谱权重不同。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 当 $\alpha=1$ 时 $\lambda_0=1,\lambda_1=5/2$，于是 $K_2=1+1/2+4/7=29/14$，且 $g_0=1-1/2=1/2$、$g_1=1+1/2-4/7=13/14$。兄弟柱 $00,01$ 的容量为 $2/(K_2+g_1)=2/3$，正好是父柱的容量。远离柱 $00,10$ 共前缀长度零，容量为 $2/(K_2+g_0)=7/9$。相同单柱容量下，兄弟柱共用更多粗层贡献，固定它们的联合代价较小。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 按上一题结果，

$$
G=\frac1{14}\begin{pmatrix}29&13&7\\13&29&7\\7&7&29\end{pmatrix}.
$$

前两个柱对称，设权重为 $c_1=c_2=u$、$c_3=v$。方程 $G\boldsymbol c=\mathbf1$ 即 $3u+v/2=1$、$u+29v/14=1$。解得 $u=11/40$、$v=7/20$，皆为正；容量为 $2u+v=9/10$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 全部等深柱平均评价之和等于 $2^N$ 倍全空间平均，即 $\sum_i k_i=2^N\mathbf1$ 在 $\mathcal E_1$ 中成立。故对每个 $j$，$\sum_iG_{ji}=\langle k_j,2^N\mathbf1\rangle_{\mathcal E_1}=2^N$，于是 $G^{-1}\mathbf1=2^{-N}\mathbf1$。式 (36.2) 给容量 $2^N 2^{-N}=1$，极小函数正是常数一。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 两柱公共前缀长度零，故 $G_{12}=G_{21}=1/2$；$K_1=3/2$，$K_2=3/2+2/(1+\lambda_1)$，其中 $\lambda_1=2^\alpha+1/2$。于是 $G=\begin{pmatrix}3/2&1/2\\1/2&K_2\end{pmatrix}$，容量

$$
\mathbf1^{\mathsf T}G^{-1}\mathbf1=
\frac{K_2+1/2}{3K_2/2-1/4}.
$$

两个评价代表虽涉及不同的 Haar 层数，但彼此在对方柱中恒定，又由不交柱的指示函数证明评价独立，因此确定公式不需要深度相等。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 深度充分大后四个柱互不相交且共同前缀长度固定，故 $G_N=K_N I_4+B$ 且 $B$ 不随 $N$ 变化。在 $\alpha\le1$ 时 $K_N\to\infty$，由逆矩阵的收敛 Neumann 级数有 $K_NG_N^{-1}\to I_4$。所以联合容量乘 $K_N$ 后趋于 $\mathbf1^{\mathsf T}\mathbf1=4$，而单柱容量为 $K_N^{-1}$，得所求比值。有限深度非对角元仍非零且为正，故联合容量不能简单作单柱容量的四倍；渐近式只表示这些固定的相互作用相对于发散的对角项逐渐变小。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 全部自由时和式中没有固定层，容量倒数为一，故整个空间容量为一。没有自由位时 $b_n=0$、所有层固定，容量倒数为 $1+\sum_{n\ge0}2^n/(1+\lambda_n)=K_\infty$，这与第 34 章的点容量一致，在 $\alpha>1$ 时为正，在 $\alpha\le1$ 时为零。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 固定位是奇数位 $n+1=2j+1$，故 $n=2j$、$b_{2j}=j$，精确级数为

$$
\operatorname{cap}_1(F_B)^{-1}
=1+\sum_{j\ge0}\frac{2^j}{1+\lambda_{2j}}.
$$

由 $\lambda_{2j}\asymp2^{2\alpha j}$，级数收敛当且仅当 $1-2\alpha<0$，即 $\alpha>1/2$。等号时非零项与正常数同阶，发散。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** $b_n/n\to2/3$，故维数 $d=2/3$，临界为 $\alpha=1/3$。第 $3j$ 位固定（$j\ge1$）对应 $n=3j-1$，此时累计自由数 $b_{3j-1}=2j$，所以级数项为 $2^{j-1}/(1+\lambda_{3j-1})$，与 $2^{(1-3\alpha)j}$ 同阶。临界 $\alpha=1/3$ 时项不趋零，故容量为零；严格大于临界才有正容量。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 对 $\gamma=1$ 和 $\gamma=2$，取 $n$ 足够大后 $b_n=\lfloor 2n/3+\gamma\log_2(n+2)\rfloor$，相邻差是零或一。用一个适当长度的有限前缀安排初始累计自由数，再按差值决定以后各位是否自由。两集合的 $b_n/n$ 均趋于 $2/3$，所以 Hausdorff 维数均为 $2/3$；占用柱总原测度 $2^{b_n-n}$ 均趋零，故原测度为零。因 $\alpha+d=1$，固定层的贡献分别与 $(n+2)^{-1}$、$(n+2)^{-2}$ 同阶。固定层渐近密度为 $1/3$，前者发散、后者收敛；第一集合容量零，第二容量正。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 取第 $N$ 层的最优概率测度 $\nu_N$，它只需满足该层占用柱的最优质量，不保证是更细一层的最优解。若容量为正，各级最小截断能量有共同有限上界 $L=\operatorname{cap}_1(F)^{-1}$。由紧集概率测度的弱紧性选收敛子列 $\nu_{N_j}\to\nu_*$。对固定 $M$，测试函数是有限个支撑于开闭柱的连续 Haar 波形 $h_w$（$|w|<M$）及常数一，其积分在弱收敛下逐项收敛，所以 $\mathcal I_M(\nu_*)=\lim_j\mathcal I_M(\nu_{N_j})\le L$。取全部 $M$ 上确界得 $\mathcal I(\nu_*)\le L$；由每层最小值的极限又有反向不等式，故 $\nu_*$ 达到全层能量最小值，而不需要原最优测度随层级一致。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 对 $\theta=4\pi\xi/3^n$，绝对值平方为 $(1-p)^2+p^2+2p(1-p)\cos\theta=1-4p(1-p)\sin^2(\theta/2)$。在 $\xi=1$ 时，若 $p\ne1/2$，$4p(1-p)<1$ 故严格正；若 $p=1/2$，零值需 $4=(2j+1)3^n$，不可能。又因 $3^{-n}$ 衰减，远端因子绝对值平方距一的差是 $O(3^{-2n})$，乘积绝对值严格正。$p=0$ 时 $X=0$，$\mu_0=\delta_0$；$p=1$ 时 $X=\sum2/3^n=1$，$\mu_1=\delta_1$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 代入 $\xi=3^m/2$，前 $m$ 项的相位 $4\pi\xi/3^n=2\pi3^{m-n}$ 是整圈，因子一，后面剩下频率 $1/2$ 的所有因子。从上题，$p\ne1/2$ 时皆非零；$p=1/2$ 的余弦因子为 $\cos(\pi/3^n)$，也不为零，且尾部趋一的差可和。故 $\widehat\mu_p(1/2)\ne0$，共振精确成立。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 在 Cantor 集上 $\sin^2(\pi(x-1/2))\ge1/4$，所以 $F_N(x)\le4/N$。其常数项为一，其余系数的绝对值之和为 $2\sum_{k=1}^{N-1}(1-k/N)=N-1$。故
$$
\max_{1\le k<N}|\widehat\nu(k3^m)|
\ge\frac{1-4/N}{N-1}=\frac{N-4}{N(N-1)}.
$$
$N=7$ 给 $3/42=1/14$，$N=8$ 给 $4/56=1/14$。两种核在这个估计中均给同一常数，前者只需检测六个频率。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 第 $n$ 层任意三进制柱质量为 $3^{-n}$，正是其长度。这些柱生成 Borel 集，端点零测度，所以分布等于均匀测度。积分 Fourier 变换得 $(1-e^{-2\pi i\xi})/(2\pi i\xi)$（$\xi=0$ 为一）。数字乘积的第 $m+1$ 因子在 $\xi=3^m$ 时恰为 $(1+e^{-2\pi i/3}+e^{-4\pi i/3})/3=0$；这与上一章中只留零、二的乘积因子的非零性有根本区别。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 取被避开的开弧中心 $a$，将其长度适当缩小使它半长为 $0<\eta<1/2$。对 $x\in E$，圆周距离 $d(x,a)\ge\eta$，于是平移核 $F_N(x-a)$ 的值至多 $1/[N\sin^2(\pi\eta)]$。取整数 $N$ 使此值不超过 $1/2$。令 $\nu_m$ 为乘 $b^m$ 模一的推前，归纳知支撑仍在 $E$。核的常数项为一、非零频率系数绝对值之和为 $N-1$，故至少有一个 $1\le k\le N-1$ 满足 $|\widehat\nu_m(k)|\ge1/[2(N-1)]$。使用 $\widehat\nu_m(k)=\widehat\nu(kb^m)$，可取 $K=N-1,c=1/[2(N-1)]$，完全与测度和 $m$ 无关。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 由 (39.2)，$I_{101}$ 质量 $(1/2)(1/4)(1/2)=1/16$，$I_{010}$ 质量 $(1/4)(1/2)(1/4)=1/32$，$I_{111}$ 质量 $(1/2)^3=1/8$。总质量是 $(w_0+w_1+w_2)^3=1$，因为所有 27 个词各出现一次。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** $0222$ 的质量 $(1/4)^4=1/256$，$1000$ 的质量 $(1/2)(1/4)^3=1/128$，比为二。任意相邻词的共同前缀不变，末尾的二和零互换，而它们权重相同。惟一变化的非尾部数字由零变一或由一变二，故新旧比恰为二或二分之一。球半径一个柱长，除了所在柱最多再遇到左右各一柱，零测度端点不影响；两份邻柱各至多是所在柱质量的两倍，故上界五倍。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** $-\sum w_j\log w_j=-2(1/4)\log(1/4)-(1/2)\log(1/2)=3\log2/2$，除以 $\log3$ 即 $d=3\log2/(2\log3)$。$d<1$ 等价于 $\log8<\log9$，显然成立。若 $\sigma$ 为 $2Z$ 的分布，则 $\sigma(B(2x,r))=\rho(B(x,r/2))$。分母 $\log r$ 和 $\log(r/2)$ 之比趋于一，所以几乎处处有同一局部维数 $d$，不会因尺度整体改变而变成一。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 截断后缀为 $A_{m+1}/3+A_{m+2}/9$。偶数 $m$ 对应数字对 $(A_1,A_2),(A_3,A_4),\ldots$，奇数 $m$ 对应 $(A_2,A_3),(A_4,A_5),\ldots$；每个系列内部数字对互不重叠，故独立同分布（两个系列之间不必独立）。强大数定律各给同一截断期望。后缀尾差至多 $k/9$，指数函数对实参数的 Lipschitz 常数为 $2\pi$，故截断期望与 $\widehat\mu(1)^k$ 的绝对差至多 $2\pi k/9$。这仍不为零的误差上界，必须将块长度 $L$ 任意提高再令它趋于无穷，才能得到完整后缀的精确极限。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 每个 $a_{j,n}$ 改为概率 $p$ 的独立 Bernoulli 变量；$(A_n)$ 仍独立同分布，取值范围与后缀估计 (39.8) 完全相同。重复分块强大数定律得到时均指数的极限 $\widehat\mu_p(1)^k\ne0$，后者由上一章证明。Lebesgue 几乎处处的时间平均仍为零，因此存在零长度 Borel 集承载卷积全部质量，纯奇异。因为 $0<p<1$，两种 Cantor 数字的任一有限词概率均正，支撑是整个 $C$；二次及以后支持恰为 $[0,k]$ 的同一集合相加归纳仍成立。偏置后还需另行处理相邻柱的长串进位权重，不能直接套用本章的二次卷积局部维数数值。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 向量长为五，故概率 $(2/\pi)\arcsin(1/2)=1/3$，确实不超过线性界 $1/2$。旋转向量只平移方向角坐标，模 $\pi$ 的均匀分布不变，仍为 $1/3$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 由于 $0<\cos u\le1$ 在积分开区间内成立，$\cos^{-s}u\ge1$，故 $C_s\ge1$。当 $s\uparrow1$，积分核单调趋向 $\sec u$；令 $v=\pi/2-u$，$\cos u=\sin v\le v$，从而极限积分支配发散的 $\int_0^{1/2}dv/v$，由单调收敛得到趋于无穷。扩张后点对距离乘 $\lvert a\rvert$，由推前定义立即有 $I_s((a\cdot)_*\lambda)=\lvert a\rvert^{-s}I_s(\lambda)$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** Markov 不等式给 $\lambda(U_s^\lambda>2J)\le J/(2J)=1/2$（非零概率且能量有限必有 $J>0$）。任意开球 $B(c,r)$ 若遇到 $A$，取交点 $x$，球包含于 $B(x,2r)$，其质量至多 $2J(2r)^s$。若一组球覆盖 $A$，舍去未遇到 $A$ 的球并用可数次可加性上界，得到 $1/2\le 2^{s+1}J\sum_i r_i^s$，即 $\sum_i r_i^s\ge1/(2^{s+2}J)$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 单点情形卷积为 $k_\delta$，范数平方为 $2\delta/(4\delta^2)=1/(2\delta)$。两点等质量时卷积为两窗口的平均。每个窗口自身的积分平方为 $1/(2\delta)$，交积为 $(2\delta-a)_+/(4\delta^2)$，故范数平方是
$$
\frac1{4\delta}+\frac{(2\delta-a)_+}{8\delta^2}
=\begin{cases}
(4\delta-a)/(8\delta^2),&a<2\delta,\\
1/(4\delta),&a\ge2\delta.
\end{cases}
$$
固定 $a>0$ 并让 $\delta\downarrow0$，仍发散。原子质量使逆距离核在具有正乘积测度的对角点为无穷，故 $I_1$ 不可能有限；不满足该结论的前提。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 在密度存在的满方向测度集合上，若 $\mathcal L^1(\pi_\theta K)<b$，则由 (40.9) 必有 $\|f_\theta\|_2^2>1/b$。投影长度关于方向可测：紧投影到每个方向的 Hausdorff 距离随方向连续，开厚化长度可以用连续距离函数的指示积分测量，再令厚度趋零得到长度。Markov 不等式与 (40.8) 给方向概率不超过 $bI_1(\mu)$，同时不超过一。仅由方向测度估计无法保证每个方向，例如本章四角积的坐标轴投影就是长度零。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** $\pi_0(x,y)=x$。当 $\delta<\min(t,1-t)$，窄带测度对 $g$ 的读数为 $(2\delta)^{-1}\int_{t-\delta}^{t+\delta}\int_0^1 g(x,y)\,dy\,dx$。在紧正方形上的一致连续性给极限 $\int_0^1g(t,y)\,dy$，即竖直纤维上的均匀单位长度测度，总质量一。若 $t<0$，当 $\delta<-t$ 时带和正方形无交，总质量零，弱极限为零。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 交区间长度 $(2\delta-a)_+$，每份归一化为 $(2\delta)^{-1}$，所以加权平均为 $(2\delta-a)_+/(4\delta^2)$。它被 $(2\delta)^{-1}\mathbf1_{a<2\delta}$ 控制，对 $a=\lvert\pi_\theta(v)\rvert$ 的方向积分至多 $\min(1,2\delta/\lvert v\rvert)/(2\delta)\le\lvert v\rvert^{-1}$。错误地把每份带测度再乘 $(2\delta)^{-1}$，点对权重会整体多乘 $(2\delta)^{-2}$，所获界不再与 $\delta$ 无关；在练习 41.1 正方形例子内，原带质量为一而错误带质量趋于无穷，也不能弱收敛到有限切片测度。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 按两个坐标的次序分半，并令 $r=x-y$，有
$$
I_s(\lambda)=2\int_0^1\int_0^x (x-y)^{-s}dy\,dx
=\frac2{1-s}\int_0^1x^{1-s}dx
=\frac2{(1-s)(2-s)}.
$$
$s\ge1$ 时，每个 $x>0$ 的内积分发散，故总能量无穷。它的实际切片维数是一；所有 $s<1$ 的有限能量证明可任意逼近这一维数，但不能承诺端点能量 $I_1$ 有限。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 上界 $\int G_j\le1/j$ 不是可和上界，不能从 Tonelli 得出 $\sum_jG_j$ 几乎处处有限（例如 $G_j=j^{-1}\mathbf1_{[0,1]}$ 就不成立）。不过取子列 $j=2^k$，有 $\sum_k\int G_{2^k}\le\sum_k2^{-k}<\infty$，可推出 $G_{2^k}(t)\to0$ 几乎处处。子列对应覆盖直径仍趋零，足以证明 $\mathcal H^{u-1}$ 为零。最后对可数 $u>d$ 取极限仍得维数上界。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 上一章已证明 $C+C=[0,2]$，所以对角投影为 $[0,\sqrt2]$，长度为 $\sqrt2$。截距零要求 $x+y=0$，只能得 $(0,0)$；截距 $\sqrt2$ 要求 $x+y=2$，只能得 $(1,1)$；两者维数均为零。截距 $1/\sqrt2$ 要求 $x+y=1$，由 $1-C=C$ 知切片是 $\{(x,1-x):x\in C\}$，放大 $\sqrt2$ 的相似像，维数 $\log2/\log3$，严格大于 $d-1=\log4/\log3-1$。此对角方向的投影概率由二次卷积放缩得到，是纯奇异测度，并不满足 (41.7) 要求的典型方向密度前提；也不能从投影长度推得每个截距的纤维维数。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1 解。** 根全部三个候选边均关闭的概率为 $q_1=(2/3)^3=8/27$。均值 $m=3(1/3)=1$，方差 $\sigma^2=3(1/3)(2/3)=2/3$。临界情形由定理 42.1 知最终灭绝概率为 $1$。尽管每代 $\mathbb EZ_n=1$，几乎每个样本最终都有 $Z_n=0$。这正说明不能把非零均值当作实际存活概率。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2 解。** $m=3/2>1$。由首层条件独立，灭绝方程为 $q=(1/4+3q/4)^2$；展开得 $9q^2-10q+1=0$，两根为 $1/9,1$。最小根给灭绝概率 $1/9$，存活概率 $8/9$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3 解。** 此时 $m=2,\sigma^2=1$，由 (42.3) 得 $\operatorname{Var}W=1/(2\cdot1)=1/2$。平方尾误差为 $(1/2)2^{-3}=1/16$。因此三代归一计数的均方根误差为 $1/4$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4 解。** 因为 $W\ge0$ 且 $\mathbb EW=1$，

$$
 1=\big(\mathbb E[W{\boldsymbol 1}_{W>0}]\big)^2
 \le \mathbb EW^2\cdot\mathbb P(W>0).
$$

在 $b=2,p=3/4$ 时，$m=3/2,\ \sigma^2=3/8$，故 $\mathbb EW^2=1+(3/8)/[(3/2)(1/2)]=3/2$。下界为 $2/3$，而精确存活概率为 $8/9$；一般情况下该二阶矩界不是等号。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5 解。** 这里假定仍处于上一节的超临界情形 $m>1$。第一层有 $b$ 个子节点，其各自子树独立。全树灭绝当且仅当这 $b$ 棵子树均灭绝，概率为 $q^b$。对 $n\ge1$，$Z_n=\sum_i Z_{n-1}^{(i)}$，故 $Z_n/m^{n-1}\to\sum_i W^{(i)}$ 几乎处处且在 $L^2$ 中。极限期望为 $b$，方差为 $b\sigma^2/[m(m-1)]$。若改用 $m^n$ 归一，上述和再除以 $m$，方差再除以 $m^2$。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1 解。** $b=2,r=1/3,p=3/4$，故存活概率为 $8/9$（练习 42.2），$m=3/2$。中三分构造满足强分离，故存活时几乎处处 $\dim_H F=\log(3/2)/\log3$，并且两个盒维数也等于该数。这里的 $F$ 可理解为序列边界或它的 Cantor 编码像。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2 解。** 深度 $n$ 有 $b^n$ 个候选柱，由 (43.3) 及 (42.3)，

$$
 \mathbb E\sum_{|w|=n}\nu(C_w)^2
 =b^n m^{-2n}p^n\mathbb EW^2
 =m^{-n}\left(1+\frac{\sigma^2}{m(m-1)}\right).
$$

实际质量为 $m^{-n}I_wW_w$，子树极限随未来分枝变化。在 $0<p<1,m>1$ 时，某个开放子树可以灭绝且质量为零，另一棵可存活且质量为正；平均分配给开放节点不能区分二者，也不满足实际的逐层质量递推。仅在确定全开放的情形 $p=1$ 及某些特殊抽样上两种方案才一致。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3 解。** 写 $a=r^{-s}$。因 $a<m$，

$$
 \begin{aligned}
 \mathbb EI_s(\nu)
 &=\mathbb EW^2\left(1+(a-1)\sum_{n\ge1}a^{n-1}/m^n\right)\\
 &=\mathbb EW^2\left(1+\frac{a-1}{m-a}\right)\\
 &=\mathbb EW^2\frac{m-1}{m-a}.
 \end{aligned}
$$

当 $s\uparrow s_*$，$a\uparrow m$，所以期望趋于无穷。这不表示在临界值以下任一个固定 $s$ 的实际能量无穷：式 (43.5) 已证明每个此类 $s$ 几乎处处有限。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4 解。** $p=1$ 时所有指标为一，$m=3$，所有 $W_w=1$。故 $\nu(C_w)=3^{-n}$，是全 $3$ 元序列均匀乘积概率。$F=K$，定理 43.2 与 43.3 给 $\dim_H F=\underline{\dim}_B F=\overline{\dim}_B F=\log3/\log5$。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5 解。** 仅凭 $Y_n\le Z_n$，用 $\log Z_n/n\to\log m$ 可得上盒维数 $\overline{\dim}_B F\le s_*$，从而下盒维数也不超过它；却得不到同阶下界，因为目前开放的柱可能以后全部消失，只留下少数实际相交柱。式 (43.6) 给条件均值 $\theta Z_n$ 和条件方差 $\theta(1-\theta)Z_n$。在存活时 $Z_n/m^n\to W>0$，用分层事件 $Z_n\ge m^n/k$ 的 Chebyshev 可和界和 Borel–Cantelli，使 $Y_n/Z_n\to\theta>0$ 几乎处处。取对数后其差除以 $n$ 消失，故两种盒维数都等于 $s_*$。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1 解。** 二叉超临界灭绝根 $q=((1-p)/p)^2=1/9$，故 $\theta=8/9$。孩子边开放且子树存活的概率 $p\theta=2/3$；由 (44.1)，$J=1$ 的概率为 $2(2/3)(1/3)/(8/9)=1/2$，$J=2$ 也为 $(2/3)^2/(8/9)=1/2$。平均骨架孩子数为 $3/2=bp$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2 解。** 两层完全分叉需要二加四等于六条边开放，以及四个末端子树都存活，所以 $\pi_2^+=(3/4)^6(8/9)^4$。固定编号单通道每步一边开一边关，末端子树存活，故 $\pi_2^-=[(3/4)(1/4)]^2(8/9)=1/32$。两者均严格正，因此可在整树存活时利用引理 44.1。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3 解。** 在给定第 $n$ 层过去信息后，各可达节点的未来边集合互不相交，所以同一世代的模式指标条件独立，从而得到二项方差估计。对于不同世代，某一子树可能包含另一子树，指标未必独立；但第一 Borel–Cantelli 引理只要求坏事件概率的和有限，不要求不同坏事件独立。若模式进一步包含末端子树是否具有无穷路径，这只依赖对应节点的未来边，仍在各同层互不相交的子树内，因而条件二项分布不变。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4 解。** 分枝均值 $bp=2$ 超临界且 $p<1$。故存活时 Hausdorff、上盒、下盒维数均为 $\log2/\log5$。Assouad 维数为全三叉树的 $\log3/\log5$，下维数为零。全局维数小于最大局部维数，理由是任意固定长的极端完全分叉模式仍有正概率。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5 解。** 在一个指定可达柱下即使条件于该柱有无穷后代，也有正概率只出现一条开放通道直到某固定深度，例如 $E_1^-$ 即有正概率。因此不能说该柱从自身开始对每个深度的全部后代都完全分叉；更不能把这种断言用于一个事先选定的固定点的前缀链。本章定理使用较弱但足够的结论：对任意固定 $k$，几乎必然存在某些深处节点满足 $E_k^+$，不要求所有 $k$ 共用同一个起点。由这些不同位置的大、小球覆盖对统一常数造成反例，从而依定义推出 Assouad 维数达到全树值。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1 解。** 共同保留概率 $P=(4/5)^3=64/125$，故 $2P=128/125>1$，存活概率正。非空时 Hausdorff 与上下盒维数为 $\log(128/125)/\log3$，正但很小。因 $P<1$，Assouad 维数仍为全树的 $\log2/\log3$（下维数为零）。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2 解。** 单份存活率分别为 $1-((1/3)/(2/3))^2=3/4$、$1-((1/10)/(9/10))^2=80/81$。共同保留概率 $P=3/5$，故共同存活率为 $1-((2/5)/(3/5))^2=5/9$。两份都存活的概率为 $(3/4)(80/81)=20/27$，共同存活事件蕴含此事件，所以条件概率为 $(5/9)/(20/27)=3/4$。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3 解。** 确定子树为三叉；与随机边保持概率 $1/2$ 相交后的均值为 $3/2>1$，故有正存活概率，非空维数为 $\log(3/2)/\log6$。原确定集维数 $\log3/\log6$、随机集非空维数 $\log(4\cdot1/2)/\log6=\log2/\log6$、全树维数 $\log4/\log6$，相加减后为 $\log(3\cdot2/4)/\log6=\log(3/2)/\log6$，与直接计算一致。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4 解。** 二叉时 $bp-1=\varepsilon$，显式存活率为 $1-((1-p)/p)^2=1-((1-\varepsilon)/(1+\varepsilon))^2=4\varepsilon/(1+\varepsilon)^2=4\varepsilon+O(\varepsilon^2)$。定理 (45.5) 的系数 $2b/(b-1)=4$，一致。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5 解。** 完全共享的两份开放指标逐边相同，即 $\xi_e^{(1)}=\xi_e^{(2)}=\xi_e$，而 $\xi_e^2=\xi_e$，所以共同边指标的开放概率仍为 $p$ 而不是 $p^2$。两份随机集合完全相同，交集就是其中任一份；当 $bp>1$ 时在非空事件上其 Hausdorff 及上下盒维数均为 $\log(bp)/\log(1/r)$，当 $bp\le1$ 时几乎必然为空。独立乘积余维规律所需的不同模型独立条件此时不成立。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1 解。** $m=bp=2$，故 $s=\log2/\log3$。$\mathbb EZ_n=m^n$，而密度总质量为 $W_n=Z_n/m^n$，所以期望一。该均值包括灭绝样本；在存活事件上极限质量正，(46.10) 得两维数均为 $\log2/\log3$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2 解。** 首层两个新指标一开一关，$\epsilon_0/p-1=1/3$，$\epsilon_1/p-1=-1$。在 (46.3) 取 $n=0$，子端编号为零与一，故 $G_0(t)=\frac12(1/3-e^{-2\pi it})$，$\Delta_0(\xi)=\Phi(\xi/2)\frac12(1/3-e^{-\pi i\xi})$。在零频率 $\Delta_0(0)=-1/3$；首层只保留半区间、密度 $4/3$，所以总质量从一变为 $2/3$，差为负三分之一，核对一致。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3 解。** $B_0=4/3,b=2,M=2$，指数系数 $b L_M^2/(4 B_0^2 M)=9L_M^2/64$。取 $L_M=6$ 时该值 $324/64=81/16=5.0625>3\log2+2$（右侧约 $4.079$），故满足所需严格条件。网格点数的指数 $3\log b$ 已被超过，剩下至少二的指数给可和概率。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4 解。** 相邻项比为 $\sqrt{(j+2)/(j+1)}\,m^{-1/2}\to m^{-1/2}<1$，故比值判别法给收敛。对于 $n=N+j$，有
$\sqrt{n+1}m^{-n/2}=\sqrt{N+j+1}\,m^{-N/2}m^{-j/2}\le\sqrt{N+1}m^{-N/2}\sqrt{j+1}m^{-j/2}$。求和后得到常数倍 $\sqrt{N+1}m^{-N/2}$，恰是 (46.9) 证明中高层尾项的统一界。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5 解。** 因 $s-t>0$，函数 $\sqrt{\log(2+r)}(1+r)^{-(s-t)/2}$ 在 $r\ge0$ 上有界（连续且无穷远趋零）。将 (46.9) 除以正总质量 $W$，再分离 $(1+|\xi|)^{-t/2}$，即可吸收剩余因子得到常数 $C_t$。若 $t=s$，剩余因子为 $\sqrt{\log(2+r)}$，无界，所以此方法不能给严格端点幂次的无对数统一常数。这不影响由指数的上确界定义的 Fourier 维数。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1 解。** $m=3/2$，(47.3) 给 $\mathbb E W^2=1+(1/4)/(1/2)=3/2$，因 $\mathbb EW=1$ 可得方差 $1/2$。分枝子数的方差为 $2(3/4)(1/4)=3/8$，第 42 章给 $\operatorname{Var}W=(3/8)/((3/2)(1/2))=1/2$，完全一致。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2 解。** 当 $\xi=b^N$，初始 $\Phi(b^N)=0$，且 $1\le k\le N$ 时 $\xi/b^k=b^{N-k}$ 为正整数，$\Phi$ 亦为零。剩余项代入 $k=N+j$ 得
$\mathbb E|\widehat\mu(b^N)|^2=(1-p)m^{-N}\sum_{j\ge1}m^{-j}|\Phi(b^{-j})|^2$。
在频率一时初始项 $\Phi(1)=0$，其余级数恰为这个和（含 $1-p$ 因子），故精确关系
$\mathbb E|\widehat\mu(b^N)|^2=m^{-N}\mathbb E|\widehat\mu(1)|^2$。这是真正的期望尺度自相似关系，不断言逐样本有同样的等式。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3 解。** $m=2$，$s=\log_4 2=1/2$，故 (47.6) 给 $\mathbb E I_{1/4}(\mu)<\infty$，$\mathbb E I_{1/2}(\mu)=\infty$。一个非负随机变量可能每次都有限、却有无限期望（例如满足 $\mathbb P(X=k)=1/[k(k+1)]$ 的正整数值变量），所以仅凭期望无限不能证明几乎处处无限。这里真正的逐样本临界无穷由定理 47.4 的覆盖计数另行证明。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4 解。** 原子情形能量已无穷。非原子时 $\sum\rho_w^2\ge 1/(9m^n)$，对每层的核增量 $m^n-m^{n-1}$ 相乘得至少 $(1-m^{-1})/9$。连同零层的质量平方一，前 $N$ 层累计下界为 $1+N(1-m^{-1})/9$，随 $N\to\infty$ 发散。该下界仅使用覆盖数量与概率质量，不要求测度与构造的鞅测度相同。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5 解。** 由假设，高频能量被积函数有上界 $C^2|\xi|^{-1}(\log|\xi|)^{-2}$，从三至无穷的积分经 $v=\log|\xi|$ 换元变为 $\int_{\log3}^\infty v^{-2}dv$，有限。低频处 Fourier 变换由总质量控制、$|\xi|^{s-1}$ 在零附近可积，故 (47.5) 给 $I_s(\rho)<\infty$。若该测度支撑在本模型非空样本的集合上，定理 47.4 对几乎所有存活样本则给 $I_s(\rho)=\infty$，矛盾。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1 解。** 条件 $s+t\ge d+2\sigma$ 为 $1+6/5\ge2+2\sigma$，即 $2\sigma\le1/5$。故可直接保证最高 $H^{1/10}$；因为提供的是实际指数一的衰减与实际有限的 $I_{6/5}$，定理 48.1 包含等号，不需要再将 $1/10$ 降为严格较小的指数。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2 解。** 对正长度需要 $0.37k>1$，最小正整数 $k=3$（$1.11>1$）；可选实际指数如 $s=0.35$，三重和的指数和仍为 $1.05$。对连续密度进而包含开区间，需要 $0.37k>2$，最小为六（$2.22>2$）；例如同样选择 $s=0.35$ 给 $6s=2.1$。这是在存活样本具有所述 Fourier 衰减时的充分保证，不说明较少重和不可能有正长度或内点。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3 解。** $S=1/2+1/4+3/4+2/3=13/6$。条件 $S>1+2\sigma$ 等价于 $0\le\sigma<7/12$，可直接保证这个范围的 Sobolev 密度。$S>2$，故 Fourier 变换绝对可积，密度有连续代表。因此还得到非空开区间包含于四重和集；未证明 $H^{7/12}$ 端点，因为当前纯幂估计在那里只给临界对数积分。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4 解。** 卷积仍为概率测度，其密度几乎处处支撑于紧和集 $A+B$，故 $1=\int_{A+B}h\le |A+B|^{1/2}\|h\|_2\le3|A+B|^{1/2}$。所以和集体积至少 $1/9$；这个结论并不要求其支撑内部已知含有开球。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5 解。** 平方后极坐标的高频上界正比于 $\int_3^\infty r^{d-1}r^{-d}(\log r)^{-2\gamma}dr$。令 $u=\log r$，得到 $\int_{\log3}^\infty u^{-2\gamma}du$，当且仅当 $\gamma>1/2$ 收敛。此时低频由有限总质量控制，整体 Fourier 变换在 $L^2$，故有平方可积密度。纯幂端点 $\gamma=0$ 给发散的 $\int dr/r$；它是上界积分而不是下界，所以不能从发散直接断言该具体测度无 $L^2$ 密度。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1 解。** 点态估计平方给 $|\widehat\mu(r\omega)|^2\le C^2(1+r)^{-6/5}$，故同一界适用于球面平均 $G(r)$。在二维高频判据积分被 $\int_1^\infty r^{1-12/5}dr=\int_1^\infty r^{-7/5}dr$ 控制，有限。低频由概率质量一控制，故 (49.5) 成立，该距离测度有 $L^2$ 密度并且距离集正长度。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2 解。** 平方后与 $r^{2}$ 相乘，高频积分不超过 $C^2\int_3^\infty r^{-1}(\log r)^{-3/2}dr$。令 $v=\log r$，它变成 $C^2\int_{\log3}^\infty v^{-3/2}dv$，有限。若对数指数改为 $1/2$，上界积分为 $\int_{\log3}^\infty v^{-1}dv$，发散，故该估计无法保证判据成立；由于只是估计上界，也不能据此证明实际距离测度必无平方可积密度。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3 解。** 代 $d=2$，$\Gamma(d/2)=1$，所以

$$
 \int_{\mathbb S^1}|\omega_1|^{-s_1}|\omega_2|^{-s_2}d\sigma
 =\frac{\Gamma((1-s_1)/2)\Gamma((1-s_2)/2)}
        {\pi\Gamma(1-(s_1+s_2)/2)} .
$$

当两个指数均趋零，分子趋 $\Gamma(1/2)^2=\pi$，分母趋 $\pi\Gamma(1)=\pi$，比值一，正是常值一在归一化圆周概率测度下的积分。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4 解。** 三维阈值 $d/2=3/2$。取实际指数 $s_1=0.39,s_2=0.44,s_3=0.79$，分别严格小于三集维数，和为 $1.62>1.5$，且每个在 $(0,1)$ 内。于是当各存活样本的 Salem 衰减成立时，推论 49.2 给乘积距离测度的平方可积密度和距离集正长度。该距离测度将两个端点都按照乘积概率测度平均，而没有对任一个固定端点提供谱估计；不能将平均结论替换为所有钉住距离的结论。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5 解。** $d=2$ 时未归一圆周面积 $\kappa=2\pi$，$D=2$，故 $\|g\|_2^2\le \kappa^2 D M=8\pi^2M$。距离测度质量一，$1=\int_{\mathcal D(E)}g\le|\mathcal D(E)|^{1/2}\|g\|_2$，于是 $|\mathcal D(E)|\ge 1/(8\pi^2M)>0$。这是在给定实际球面平方强度积分上界时的定量长度保证。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1 解。** $d-s-t=2-7/4-1/2=-1/4$，故二进层贡献上界为 $C2^{-j/4}$，可和。由定理 50.1，对该方向 Frostman 测度几乎每个方向，源投影具有平方可积密度，并且非零源投影的支撑有正长度。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2 解。** 由 (50.6)，坏方向维数至多 $3-9/4=3/4$。方向球面 $S^2$ 维数为二，这不仅给方向面积零，还定量限制坏方向自身的 Hausdorff 维数。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3 解。** $\lambda_R(B(z,L))\le R\eta(S^{d-1})$。而 $L\ge R/4$，有 $R^{-t}L^{t+1}\ge 4^{-(t+1)}R$，故乘常数 $4^{t+1}\eta(S^{d-1})$ 即得 (50.3)，不依赖具体球心、半径和频率尺度。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4 解。** $d-s-t=2-3/2-1/2=0$，故每个二进层仅得常数上界，求和时上界发散。它不保证实际积分发散，因为实际层贡献可能显著小于上界而可和；也不能推出有限，需要额外衰减或其他结构处理端点。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5 解。** $d-D=0$，所以坏方向集合 Hausdorff 维数至多零（可能空，也可能有零维的例外）。若一个方向紧集有正维数，它不可能全部包含在坏集合中；这与该集是否具有正球面面积无关。但维数结论并不保证该紧集的每个方向都好。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1 解。** $(d+1-s-t)/2=(3-16/5)/2=-1/10$，所以每层 $L^2(d\nu)$ 范数上界 $C2^{-j/10}$ 可和。定理 51.1 给对 $\nu$ 几乎每个中心，距离测度绝对连续且远离零局部平方可积。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2 解。** 坏中心维数至多 $3+1-9/4=7/4$，严格小于 $E$ 本身的维数 $9/4$，故 $E$ 不可能全部为坏中心，至少存在一个 $x\in E$ 使固定中心距离集有正长度。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3 解。** 有界区域上的 Lebesgue 测度有球质量上界 $\kappa_d r^d$，可取 $t=d$，故 (51.4) 指数为 $(1-s)/2<0$。因此逐频范数可和，由定理 51.1 对区域内 Lebesgue 几乎每个中心，距离测度有远离零的局部 L² 密度。这一结论不要求中心也属于源集。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4 解。** $3-3/2-3/2=0$，逐频 $L^2$ 范数上界为常数，不能据此求和。两点距离平均测度是 $\int\mathcal D_x\,d\mu(x)$，其绝对连续及密度有限性不能逆推出几乎处处条件测度绝对连续，例如把 Dirac 测度 $\delta_x$ 对 $[0,1]$ 的 Lebesgue 测度平均就得到 Lebesgue 测度，而每个条件测度均为原子。因此须有本章额外的固定中心估计。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5 解。** $\mathcal D_x(\{0\})=\mu(\{x\})\le\mu(B(x,r))\le Cr^s$，因 $s>0$ 令 $r\downarrow0$ 得零。正半轴可被可数个远离零的开区间覆盖，若每一区间上距离测度绝对连续且零处无原子，则整个非负半轴绝对连续。但各区间 L² 范数可能随着下端点趋零而增长，例如 $r^{-1/2}$ 在 $(0,1]$ 的局部 L² 范数有限，整个区间上的平方积分却发散，故局部结论不自动给全局 L² 界。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1 解。** 最长共同前缀长度为 $k$ 时，首个不同数字贡献 $2\cdot3^{-(k+1)}$，剩余尾项之差绝对值至多 $\sum_{j>k+1}2\cdot3^{-j}=3^{-(k+1)}$。因此距离下界为 $3^{-(k+1)}$、上界 $3\cdot3^{-(k+1)}=3^{-k}$，正好是 (52.1)。数字频率是符号空间位置比例，不是 Euclidean 区间上集合的 Lebesgue 密度；Cantor 集自身的 Lebesgue 测度即为零。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2 解。** 设独立 Bernoulli 参数 $p=k/n$，正好出现 $k$ 个一的概率为 $\binom nk p^k(1-p)^{n-k}\le1$。移项给 $\binom nk\le p^{-k}(1-p)^{-(n-k)}=e^{nh(p)}$，端点直接成立。当 $n=4,k=1$，实际数目四，而上界为 $\exp(4 h(1/4))=4(4/3)^3=256/27>4$。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3 解。** 由 (52.9)，$E(0,1/2)$ 维数零；$E(1/4,3/4)$ 维数 $h(1/4)/\log3$，因为 $h(1/4)=h(3/4)$；$E(1/2,1/2)$ 维数 $\log2/\log3$。熵在区间内部正，且在 $1/2$ 处达到严格最大值，故三个维数依次严格增加。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4 解。** 令块参数为 $p^{(j)}$。在 $N_j$ 末端，期望频率 $\bar p_{N_j}$ 是之前期望频率与本块参数的凸组合，前者的比例为 $N_{j-1}/N_j$。因此 $|\bar p_{N_j}-p^{(j)}|\le N_{j-1}/N_j\to0$，奇偶子列分别趋 $1/10,9/10$；所有中间期望频率都在两参数之间。独立有界变量满足 $\sum\operatorname{Var}(X_i)/i^2<\infty$，故 $F_n-\bar p_n\to0$ 几乎处处，得到真实频率相同的上下极限。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5 解。** 取 $N_j=2^{j^2}$，从 $N_{j-1}+1$ 至 $N_j$ 的所有数字奇数块取零、偶数块取一。由于 $N_{j-1}/N_j\to0$，奇偶块末的频率分别趋于零、一，而所有频率在零一之间，故上下极限正是零、一。任意预先指定有限前缀，随后执行相同的交替长块构造，有限前缀对越来越长的平均的贡献趋零，仍满足这两个极限。因此 Hausdorff 维数零不表示集合为空，也不表示它无法有很多延拓选择。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1 解。** $h'(p)=\log((1-p)/p)>0$ 对 $0<p<1/2$，故在 $[1/8,1/4]$ 上严格增加。由 (52.9)、(53.4) 分别得 $\dim_H=h(1/8)/\log3$，$\dim_P=h(1/4)/\log3$，后者严格更大。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2 解。** 对 $E(1/4,3/4)$，端点熵相同且区间含 $1/2$，故 $\dim_H=h(1/4)/\log3$，$\dim_P=\log2/\log3$，两者严格不等。$E(1/2,1/2)$ 是有固定频率极限的集合，两个公式皆给 $\log2/\log3$。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3 解。** 相交柱集至多 $3^{nt}$，每个小质量柱集测度小于 $3^{-ns}$，故其并的测度不超过 $3^{-n(s-t)}$。这是可求和的几何级数；Borel–Cantelli 引理给几乎处处的点只在有限多个这样的选中柱集中。对覆盖集内典型点，因其所属每层柱都与覆盖集相交，故最终所属柱质量至少 $3^{-ns}$，上局部维数不超过 $s$。因此不存在其中上局部维数大于 $s$ 的正测度子集。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4 解。** 前缀 $10110$ 长度五，含三个一。附上例如三百个零，总长度三百零五，频率 $3/305<1/100$；然后再附上三万零一百个一，频率 $(30100+3)/(30100+305)=30103/30405>99/100$。一般任意有限前缀后，都能用足够长的全零或全一块达到任意严格频率阈值并超过任给长度 $N$，所以每个柱集中都存在满足 $U_{k,N}^-$ 或 $U_{k,N}^+$ 的序列，两种开集均稠密。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5 解。** 任意 $n$ 位前缀之后再接一个频率极限为 $1/4$ 的序列（例如重复含一个一的四位周期词），所得整体频率仍趋 $1/4$。因此每个 $n$ 位柱集都与该集相交，$N_n=2^n$，上盒维数等于 $\log2/\log3$。但 (53.4) 给 packing 维数 $h(1/4)/\log3<\log2/\log3$。原因是 (53.1) 允许先将集合拆成可数个子集再取盒维数上界；这里可按数字频率进入某小区间的最终时刻分解，故 packing 可小于整个稠密集的上盒维数。

</div>
