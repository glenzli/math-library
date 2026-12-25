# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 由定义 1.2，凸组合的两个坐标分别是原来各点相应坐标的加权平均。第一坐标仍在 $[0,2]$ 内，第二坐标仍在 $[0,1]$ 内，故 $\operatorname{conv}F\subseteq[0,2]\times[0,1]$。

反过来，给定矩形内的 $(x,y)$，置 $s=x/2$、$t=y$。按题目中四个点的顺序，取系数
$$
(1-s)(1-t),\qquad s(1-t),\qquad (1-s)t,\qquad st.
$$
因为 $s,t\in[0,1]$，四个系数都非负。其和为 $(1-s)((1-t)+t)+s((1-t)+t)=1$。组合后的第一坐标为 $2[s(1-t)+st]=2s=x$，第二坐标为 $(1-s)t+st=t=y$。因此矩形中的每个点都在凸包中，两集合相等。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 按定义 1.8，$\sum_i a_i v_i=0$ 的两个坐标条件分别是 $a_1-a_3=0$ 和 $a_2-a_4=0$。再用 $a_1=1$ 和 $\sum_i a_i=0$，得到
$$
(a_1,a_2,a_3,a_4)=(1,-1,1,-1).
$$
正的 $a_i$ 出现在第 $1$、$3$ 项。这两项的比值同为 $(1/6)/1=1/6$，所以定理 1.9 的消元步长为 $t_*=1/6$。从原系数中减去 $t_*a_i$ 得
$$
(\lambda_1',\lambda_2',\lambda_3',\lambda_4')
=\left(0,\frac23,0,\frac13\right).
$$
第 $1$、$3$ 项同时消失。新的凸组合是 $p=\frac23v_2+\frac13v_4=(0,1/3)$。两项同时消失，是因为最小比值在两个下标处同时取得。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 给 $0,e_1,\ldots,e_d$ 各分配权重 $1/(d+1)$，得到的凸组合就是 $z$，故由定义 1.2 有 $z\in\operatorname{conv}S$。

现在任取一个表示 $z$ 的凸组合。把重复出现的点的系数合并，未出现的点权重记为零。设合并后 $0$ 的权重为 $\mu_0$，$e_i$ 的权重为 $\mu_i$。由于 $e_i$ 只在第 $i$ 个坐标上有一个 $1$，比较第 $i$ 个坐标可得 $\mu_i=1/(d+1)$，对每个 $1\le i\le d$ 都成立。又因权重和为 $1$，
$$
\mu_0=1-\sum_{i=1}^d\mu_i=\frac1{d+1}>0.
$$
所以每个点都必须出现在某个正系数项中，至少需要 $d+1$ 项。这说明定理 1.9 的上界对每个正整数 $d$ 都不能普遍减小。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 按定义 1.10，要取的是 $ax+by$ 在 $S$ 上的上确界。若 $a>0$，固定 $y=1$ 并令 $x\to+\infty$，读数无上界，故 $h_S(a,b)=+\infty$。

若 $a\le 0$，则 $ax\le 0$，且由 $0<y\le 1$ 知 $by\le\max\{0,b\}$。所以 $\max\{0,b\}$ 是上界。若 $b\ge 0$，取 $(x,y)=(1/n,1)$，读数趋于 $b$；若 $b<0$，取 $(x,y)=(1/n,1/n)$，读数趋于 $0$。这两种点列都在 $S$ 中，因而
$$
h_S(a,b)=
\begin{cases}
+\infty,&a>0,\\
\max\{0,b\},&a\le 0.
\end{cases}
$$
在有限的情形中，若 $a<0$，则每个点都有 $ax<0$，读数严格低于上界。若 $a=0$ 且 $b<0$，则 $by<0$，上界 $0$ 也取不到。若 $a=0$ 且 $b\ge 0$，任何 $y=1$ 的点都取到上界。因此有限值恰在 $a=0,\ b\ge 0$ 时能取到，其中 $u=0$ 时每个点都取到。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 取命题 1.6 证明中的系数单纯形 $\Delta_d\subseteq\mathbb R^{d+1}$，并令
$$
E=\Delta_d\times K^{d+1},
$$
其中 $K^{d+1}$ 是 $d+1$ 份 $K$ 的笛卡儿积。由先修 1.5，$K$ 闭且有界；命题 1.6 的证明也已验证 $\Delta_d$ 闭且有界。把 $E$ 看成一个欧氏空间的子集。它由各块坐标分别落在 $\Delta_d$ 和 $K$ 中的条件给出，因此是连续坐标投影下若干闭集原像的交，故为闭集。各块都有界，块数又有限，所以整个 $E$ 有界。再用先修 1.5，得 $E$ 紧。

定义映射
$$
G:E\longrightarrow\mathbb R^d,\qquad
G(\lambda,x_1,\ldots,x_{d+1})
=\sum_{i=1}^{d+1}\lambda_i x_i.
$$
每个输出坐标都是输入坐标的乘积之和，所以 $G$ 连续。由定义 1.2，$G(E)\subseteq\operatorname{conv}K$。反过来，由定理 1.9，凸包中每个点都可用至多 $d+1$ 个 $K$ 中的点表示。若不足 $d+1$ 项，就从非空的 $K$ 中任选一点填入空位，给这些空位配上零系数。这便得到一个 $E$ 中的原像，故 $G(E)=\operatorname{conv}K$。由命题 1.6 证明中的开覆盖论证，紧集 $E$ 的连续像仍紧，因此 $\operatorname{conv}K$ 紧。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 例 2.7 的半平面公式适用于 $a=(2,-1)$、$b=1$，其中 $\|a\|^2=5$。点 $x$ 的读数为 $5$，故
$$
P_C(x)=(3,1)-\frac45(2,-1)=(7/5,9/5),\qquad
d(x,C)=\frac45\sqrt5=\frac4{\sqrt5}.
$$
点 $z$ 的读数为 $1$，在边界上；点 $w$ 的读数为 $-1$，在半平面内。由命题 2.2，$P_C(z)=z$、$P_C(w)=w$，两点到 $C$ 的距离都是零。

由于 $x-P_C(x)=\tfrac45 a$，可用 $a$ 写这条直线的方程。中点的读数是两端读数 $5$ 与 $1$ 的平均，即 $3$，所以直线为 $2u-v=3$。$C$ 上的读数都不超过 $1$，且在 $P_C(x)$ 处等于 $1$；外点的读数为 $5$。于是 $h_C(a)=1<3<5$，按定义 2.5，这是严格分离。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 若 $u=v$，线段只有一个点，投影就是 $u$。否则令 $w=v-u\ne 0$，并记
$$
s=\frac{\langle x-u,w\rangle}{\|w\|^2}.
$$
对 $0\le t\le 1$，展开平方并配方，得到
$$
\begin{aligned}
\|x-(u+tw)\|^2
&=\|x-u\|^2-2t\langle x-u,w\rangle+t^2\|w\|^2\\
&=\|x-u\|^2-s^2\|w\|^2+\|w\|^2(t-s)^2.
\end{aligned}
$$
前两项不随 $t$ 变化。若 $s\le 0$，则 $t-s\ge -s\ge 0$，且只有 $t=0$ 取到下界。若 $s\ge 1$，则 $s-t\ge s-1\ge 0$，且只有 $t=1$ 取到下界。若 $0<s<1$，则只有 $t=s$ 使最后一项为零。因此按定义 2.1，投影为
$$
P_{[u,v]}(x)=u+\min\{1,\max\{0,s\}\}\,(v-u).
$$
三种情形分别对应端点 $u$、端点 $v$ 和开线段中的一点。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 由命题 2.4，$\langle x-p,y-p\rangle\le 0$ 对每个 $y\in C$ 都成立。而 $x_t-p=t(x-p)$，所以当 $t\ge 0$ 时，
$$
\langle x_t-p,y-p\rangle=t\langle x-p,y-p\rangle\le 0.
$$
再用命题 2.4 得 $P_C(x_t)=p$，包括 $t=0$ 的情形。

如果对某个 $t<0$ 仍有 $P_C(x_t)=p$，命题 2.4 就给出 $t\langle x-p,y-p\rangle\le 0$。除以负数 $t$，得 $\langle x-p,y-p\rangle\ge 0$。与原有的不等式合起来，说明对每个 $y\in C$ 内积都为零。反过来，若这些内积都为零，则对任意实数 $t$，$\langle x_t-p,y-p\rangle$ 也都为零；由命题 2.4，所有这些点的投影都是 $p$。

一个失败的例子是 $\mathbb R$ 中的 $C=[0,+\infty)$ 和 $x=-1$。任意 $y\in C$ 到 $-1$ 的距离是 $1+y$，所以 $p=0$。取 $t=-1$，则 $x_t=1$ 已在 $C$ 中，故 $P_C(x_t)=1\ne p$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 令 $p=P_C(x)$、$q=P_C(z)$。在 $p$ 处用 $q$ 检验命题 2.4，在 $q$ 处用 $p$ 检验同一命题，得到
$$
\langle x-p,p-q\rangle\ge 0,\qquad
\langle z-q,p-q\rangle\le 0.
$$
前式左边减去后式左边，仍不小于零。因此
$$
0\le \langle (x-p)-(z-q),p-q\rangle
=\langle x-z,p-q\rangle-\|p-q\|^2.
$$
由柯西–施瓦茨不等式，$\|p-q\|^2\le\|x-z\|\|p-q\|$。若 $p=q$，结论成立；否则除以 $\|p-q\|>0$ 即得所求。

系数 $1$ 不能统一改小。取 $\mathbb R^2$ 中的半平面 $C=\{(u,v):v\le 0\}$，以及外点 $x=(0,1)$、$z=(1,1)$。由例 2.7，两者的投影分别为 $(0,0)$ 和 $(1,0)$。投影之间的距离和外点之间的距离都是 $1$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 由命题 2.2，令 $p=P_C(x)$、$d=\|x-p\|=d(x,C)>0$。对题设中的任意单位向量 $a$，因为 $p\in C$，所以 $h_C(a)\ge\langle a,p\rangle$。再用柯西–施瓦茨不等式，得到
$$
\langle a,x\rangle-h_C(a)\le\langle a,x-p\rangle\le d.
$$
令 $a_0=(x-p)/d$。命题 2.4 给出 $\langle a_0,y-p\rangle\le 0$ 对所有 $y\in C$ 成立，并且 $y=p$ 时取等号。因此 $h_C(a_0)=\langle a_0,p\rangle$ 是有限值，并且
$$
\langle a_0,x\rangle-h_C(a_0)=\langle a_0,x-p\rangle=d.
$$
所以最大值是 $d$，且的确取到。

若另一个单位向量 $a$ 也取得最大值，则上面的两步估计都必须取等号，特别是 $\langle a,x-p\rangle=d$。因此 $\langle a,a_0\rangle=1$。由 $\|a-a_0\|^2=2-2\langle a,a_0\rangle=0$ 得 $a=a_0$，所以取得最大值的单位向量唯一。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 按题目顺序给四行编号。最后两行把 $y$ 固定为 $0$，故 $S=\{(s,0):0\le s\le1\}$。当 $0<s<1$ 时，活跃行是第 $3$、$4$ 行，它们的法向 $(0,1)$ 和 $(0,-1)$ 只张成竖直方向。由命题 3.9，这些点都不是顶点。在 $(0,0)$，活跃行是第 $1$、$3$、$4$ 行；在 $(1,0)$，活跃行是第 $2$、$3$、$4$ 行。两处都多了一个非零的水平方向法向，所以活跃法向张成 $\mathbb R^2$。全部顶点就是 $(0,0)$ 和 $(1,0)$。

$S$ 位于 $y\le0$ 一侧并与 $y=0$ 相交，所以 $y=0$ 是支撑超平面。但它截出的是整个 $S$，按定义 3.2 不是暴露面。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 按显示顺序给六行编号。第 $1$ 行不冗余，因为 $(-1,0)$ 满足其余五行而违反该行。第 $2$ 行不冗余，见证是 $(0,-1)$。第 $3$、$4$ 行互相推出，因此在保留另一行时，各自都是冗余的。第 $5$ 行由第 $2$、$3$ 行相加推出，第 $6$ 行由第 $3$ 行推出，所以两行也各自冗余。

不能同时删去第 $3$ 至第 $6$ 行。删后只剩 $x,y\ge0$，例如 $(0,2)$ 会变得可行，而它不在原可行域中。实际上，$(0,2)$ 也满足第 $5$、$6$ 行，说明即使保留这两行，第 $3$、$4$ 行也不能同时删。

两张满足要求的子表是 $\{1,2,3\}$ 和 $\{1,2,4\}$。在任一张表中，第 $3$ 或第 $4$ 行都能推出另一行，再与前两行合用就能推出原表其余约束，因此可行域不变。在这两张表中删去第 $1$ 或第 $2$ 行，仍分别有 $(-1,0)$ 或 $(0,-1)$ 作为见证；删去唯一留下的斜向约束，则 $(0,2)$ 变得可行。因此两张表都不能继续删行。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 先不加最后一行。在剩下的可行域上，
$$
x+y=(2x+y)-x\le2,
$$
而 $(0,2)$ 取到这个上界。按命题 3.13，最后一行冗余当且仅当 $\tau\ge2$。

若 $\tau<0$，非负的 $x,y$ 不可能满足 $x+y\le\tau$，所以 $P_\tau$ 和等号集都为空。若 $\tau>2$，前面算出的上界说明等号集为空。对 $0\le\tau\le2$，代入 $y=\tau-x$，剩下的条件恰为
$$
0\le x\le\tau,\qquad x\le2-\tau.
$$
因此等号集是
$$
\{(x,\tau-x):0\le x\le\min(\tau,2-\tau)\}.
$$
当 $\tau=0$ 时，它是单点 $(0,0)$，也就是整个 $P_0$，不是暴露面。当 $0<\tau<2$ 时，它是非退化线段；当 $\tau=2$ 时，它缩成单点 $(0,2)$。在 $0<\tau\le2$ 的整个范围内，原点可行且不在等号集中，所以等号集是非空真子集。由命题 3.3，恰在这个范围内它是暴露面。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 先设 $p$ 是极点。固定 $P$ 的一张有限约束表，记 $I=I(p)$。由命题 3.9，活跃法向的共同核为零。若 $x\in P$ 也满足所有活跃行的等号，则对每个 $i\in I$ 都有 $a_i\cdot(x-p)=0$，故 $x=p$。由于 $n\ge1$，共同核为零也保证 $I$ 非空。

取 $c=\sum_{i\in I}a_i$、$b=\sum_{i\in I}b_i$。由推论 3.4，$c\cdot x\le b$ 在 $P$ 上有效，且只在 $p$ 处取等。若 $c=0$，在 $p$ 处取等会推出 $b=0$，这样整个 $P$ 都取等，与 $P$ 至少含两个点矛盾。因此 $c\ne0$，且 $p$ 是所求的唯一最大点。

反过来，若 $p$ 是 $c\cdot x$ 的唯一最大点，则 $c\cdot x\le c\cdot p$ 对 $P$ 有效，等号集是非空真子集 $\{p\}$。由命题 3.3，$\{p\}$ 是一个面。按定义 3.2，若 $p$ 是两个可行点的严格凸组合，那两个点都必须属于 $\{p\}$，故 $p$ 是极点。

若 $P=\{p\}$，则 $p$ 仍是极点，也仍是任意非零线性目标的唯一最大点。但此时等号集是整个 $P$，按本章约定不是暴露面；活跃法向的和也不一定非零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 如果 $P$ 含有整条直线，推论 3.10 已证明它没有顶点。下面设 $P$ 非空且不含整条直线。固定一张有 $m$ 行的约束表。因为可行点的活跃行数只可能取 $0$ 到 $m$ 中的整数，可以选到一个使 $|I(p)|$ 最大的可行点 $p$；不需要假设 $P$ 有界。

若 $p$ 不是顶点，由命题 3.9，存在非零 $d\in K(p)$。如果每一行都满足 $a_i\cdot d=0$，那么 $p+td$ 对所有实数 $t$ 都可行，与假设矛盾。所以至少有一行满足 $a_i\cdot d\ne0$。必要时把 $d$ 换成 $-d$，使集合 $J=\{i:a_i\cdot d>0\}$ 非空。因为活跃行都与 $d$ 正交，$J$ 中没有活跃行。令
$$
t_*=\min_{i\in J}\frac{b_i-a_i\cdot p}{a_i\cdot d}>0.
$$
在 $p+t_*d$ 处，$J$ 中的行仍满足不等式，且至少一个达到最小值的行变成等号。其余行的左端不增加，因此依然可行。原活跃行的左端不变，也都保留为等号。这样就得到了活跃行数更多的可行点，与 $p$ 的选择矛盾。故 $p$ 是顶点。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 单点集的支撑函数为 $h_{\{a\}}(u)=\langle u,a\rangle$。由定理 4.10 的证明，$h_B(u)=\|u\|$。单点和闭单位球都是非空紧凸集，所以可用命题 4.4，得到对任意 $u\in\mathbb R^d$，
$$
h_K(u)=\langle u,a\rangle+r\|u\|,\qquad
h_L(u)=\langle u,b\rangle+s\|u\|.
$$
令 $w=a-b$、$c=r-s$。对任意单位向量 $u$，有
$$
|h_K(u)-h_L(u)|=|\langle u,w\rangle+c|
\le \|w\|+|c|.
$$
若 $w=0$，任意单位向量都达到上界。若 $w\ne0$ 且 $c\ge0$，取 $u=w/\|w\|$；若 $w\ne0$ 且 $c<0$，取 $u=-w/\|w\|$。这两种选择分别使 $\langle u,w\rangle=\|w\|$ 和 $\langle u,w\rangle=-\|w\|$，都达到上界。由命题 4.2，$K,L$ 非空紧凸，故定理 4.10 给出所求等式。公式也包括半径为零的情形。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 若 $s+t=0$，由 $s,t\ge0$ 知 $s=t=0$，等式两边都是 $\{0\}$。设 $s+t>0$。对任意 $x,y\in K$，
$$
sx+ty=(s+t)\left(\frac{s}{s+t}x+\frac{t}{s+t}y\right).
$$
括号内是 $K$ 中两点的凸组合，因此属于 $K$。这证明 $sK+tK\subseteq(s+t)K$。反过来，对任意 $z\in K$，有 $(s+t)z=sz+tz\in sK+tK$，所以反向包含也成立。

不要求凸性时，取 $K=\{0,1\}\subset\mathbb R$ 和 $s=t=1$。这时 $K+K=\{0,1,2\}$，而 $2K=\{0,2\}$，两者不等。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 取 $v_0=(0,0)$、$v_1=(2,0)$ 和 $v_2=(1,2)$，令
$$
T=\{\alpha v_0+\beta v_1+\gamma v_2:
\alpha,\beta,\gamma\ge0,\ \alpha+\beta+\gamma=1\}.
$$
系数组成 $\mathbb R^3$ 中一个非空闭有界凸集，因而是紧凸集。取连续线性映射下的像，得 $T$ 非空、紧且凸。对 $u=(p,q)$，$T$ 中任一点的投影都是 $0,2p,p+2q$ 的某个凸组合，因而不超过三者的最大值。取产生最大值的那个 $v_i$ 就能达到上界，所以 $h_T=H$。由命题 4.6，任何以 $H$ 为支撑函数的非空紧凸集都等于 $T$，故 $K=T$。

要把 $T$ 写成半平面的交，令 $(x,y)=\alpha v_0+\beta v_1+\gamma v_2$，并要求 $\alpha+\beta+\gamma=1$。由坐标解得唯一的一组系数
$$
\gamma=\frac y2,\qquad \beta=\frac{2x-y}{4},\qquad
\alpha=\frac{4-2x-y}{4}.
$$
反过来，这三个数的和为 $1$，代回线性组合恰好得到 $(x,y)$。因此它们非负是 $(x,y)\in T$ 的充要条件，即
$$
K=\{(x,y)\in\mathbb R^2:y\ge0,\ 2x-y\ge0,\ 2x+y\le4\}.
$$
在 $v_0,v_1,v_2$ 中的任一点，唯一的系数组只有一项为 $1$，另两项为 $0$。若该点是两个集合内点的非平凡凸组合，则那两项为零的系数在被组合的两点上也都必须为零，所以两点只能与该点重合。反过来，$T$ 中任何别的点都有至少两个正系数；在这两项之间向相反方向各转移同一小量，会得到两个不同的点，原来的点是它们的中点。因此顶点恰为 $v_0,v_1,v_2$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 由命题 4.2，$K+C,L+C$ 都是非空紧凸集。命题 4.4 给出
$$
h_{K+C}(u)-h_{L+C}(u)
=\bigl(h_K(u)+h_C(u)\bigr)-\bigl(h_L(u)+h_C(u)\bigr)
=h_K(u)-h_L(u).
$$
由定理 4.10，在单位球面上取绝对值的最大值，就得到两个 Hausdorff 距离相等。若 $K+C=L+C$，上式左侧恒为零，因而 $h_K=h_L$；命题 4.6 给出 $K=L$。

去掉 $K$ 的凸性后，在 $\mathbb R$ 中取 $K=\{0,1\}$、$L=C=[0,1]$。此时
$$
K+C=[0,1]\cup[1,2]=[0,2]=L+C,
$$
但 $K\ne L$。按定义 4.8，$K$ 中各点到 $L$ 的距离都是零；对 $x\in L$，$\operatorname{dist}(x,K)=\min\{x,1-x\}$，在 $x=1/2$ 处取得最大值 $1/2$。因此 $d_H(K,L)=1/2$，而 $d_H(K+C,L+C)=0$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 由于 $K,L\subseteq\rho B$，定理 4.10 证明中用于控制 $h_K,h_L$ 变化的常数都不超过 $\rho$。也就是说，对任意 $u,v\in S^{d-1}$，
$$
|h_K(u)-h_K(v)|\le\rho\|u-v\|,\qquad
|h_L(u)-h_L(v)|\le\rho\|u-v\|.
$$
固定 $u$，按题设选取 $v\in U$ 使 $\|u-v\|\le\delta$。于是
$$
\begin{aligned}
|h_K(u)-h_L(u)|
&\le |h_K(u)-h_K(v)|+|h_K(v)-h_L(v)|+|h_L(v)-h_L(u)|\\
&\le 2\rho\delta+\varepsilon.
\end{aligned}
$$
该上界对所有单位向量 $u$ 成立，由定理 4.10 得到距离估计。

没有共同的大小限制时，不存在所问的有限上界。四个坐标单位方向满足题设的覆盖条件，例如可取 $\delta=1$：任取单位向量 $u$，绝对值较大的分量至少为 $1/\sqrt2$，在该坐标轴上选与此分量同号的 $v$，就有 $\|u-v\|^2=2-2\langle u,v\rangle\le2-\sqrt2<1$。现在取例题 4.11 中的 $P,R$，并对任意 $\tau>0$ 考察 $\tau P,\tau R$。由命题 4.4，两个支撑函数都乘以 $\tau$，所以在四个坐标方向上仍分别相等。但由定理 4.10 和例题 4.11，
$$
d_H(\tau P,\tau R)=\tau d_H(P,R)=\frac{\tau}{\sqrt2},
$$
可以随 $\tau$ 增大而超过任意给定的有限上界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** $C$ 是含原点的三个闭半空间的交，非空、闭且凸，故可用命题 5.2。

对 $z_1=(1,1)$，取斜边中点 $p_1=(1/2,1/2)$。对每个 $(s,t)\in C$，
$$
\langle z_1-p_1,(s,t)-p_1\rangle=\frac{s+t-1}{2}\le 0.
$$
因此 $P_C(z_1)=p_1$，且 $d(z_1,C)=1/\sqrt{2}$。经过 $p_1$ 且垂直于 $z_1-p_1$ 的直线为 $s+t=1$，它与 $C$ 的交集是整条斜边 $\{(s,1-s):0\le s\le 1\}$。因为 $s+t$ 在 $C$ 上不超过 $1$，在 $z_1$ 处等于 $2$，所以 $s+t=3/2$ 严格分离二者。

对 $z_2=(2,-1)$，取顶点 $p_2=(1,0)$。因为 $s-t\le s+t\le 1$，所以
$$
\langle z_2-p_2,(s,t)-p_2\rangle=s-t-1\le 0
\qquad((s,t)\in C).
$$
因此 $P_C(z_2)=p_2$，且 $d(z_2,C)=\sqrt{2}$。经过 $p_2$ 且垂直于 $z_2-p_2$ 的直线为 $s-t=1$。要在 $C$ 内取到等号，须同时有 $t=0$ 和 $s+t=1$，故唯一接触点为 $(1,0)$。因为 $s-t$ 在 $z_2$ 处等于 $3$，直线 $s-t=2$ 严格分离 $z_2$ 与 $C$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 由命题 5.2，在 $p$ 的投影不等式中取比较点 $q$，在 $q$ 的投影不等式中取比较点 $p$，得到
$$
\langle r,p-q\rangle\ge0,\qquad \langle s,p-q\rangle\le0.
$$
因此 $\langle r-s,p-q\rangle\ge0$，也就是第二章练习 2.4 证明中用到的 $\langle z-w,p-q\rangle\ge\|p-q\|^2$。展开 $z-w=(p-q)+(r-s)$ 的平方范数，得
$$
\|z-w\|^2
=\|p-q\|^2+\|r-s\|^2+2\langle r-s,p-q\rangle
\ge\|p-q\|^2+\|r-s\|^2.
$$
若 $\|p-q\|=\|z-w\|$，则 $\|r-s\|^2=0$；反过来若 $r=s$，便有 $z-w=p-q$，所以取等号。

若 $z,w$ 是不同的外点且等号成立，则 $r=s$ 非零且 $p\ne q$。上面两条投影不等式迫使 $\langle r,p-q\rangle=0$，而对每个 $x\in C$ 都有 $\langle r,x\rangle\le \langle r,p\rangle$。因此同一个支撑超平面 $H(r,\langle r,p\rangle)$ 同时包含 $p,q$，与至多一个接触点的假设矛盾。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 记 $p=(a,a^2)$。对任意 $(s,t)\in C$，
$$
t-(2as-a^2)\ge s^2-2as+a^2=(s-a)^2\ge 0.
$$
并且在 $p$ 处取等号。所以直线 $t=2as-a^2$ 在 $p$ 处支撑 $C$。

为证唯一，设另一条在 $p$ 处支撑 $C$ 的直线按定义 5.7 取定向，非零法向为 $u=(u_1,u_2)$。将 $(a,a^2+r)$（$r>0$）代入支撑不等式，得到 $u_2r\le 0$，故 $u_2\le 0$。再将 $(a+h,(a+h)^2)$ 代入，得到
$$
(u_1+2au_2)h+u_2h^2\le 0
\qquad(h\in\mathbb R).
$$
先取 $h>0$，除以 $h$ 并令 $h\to 0$，得 $u_1+2au_2\le 0$；再取 $h<0$，除以 $h$ 时不等号反向，得 $u_1+2au_2\ge 0$。所以 $u_1+2au_2=0$。由于 $u\ne 0$，必有 $u_2<0$，于是 $u$ 是 $(2a,-1)$ 的正倍数。经过 $p$ 且具有这个法向的直线只有一条，即 $t=2as-a^2$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 由命题 5.2，$p=P_C(z)$ 存在。对任意满足 $\|u\|\le 1$、$h_C(u)<+\infty$ 的 $u$，因 $p\in C$，有 $h_C(u)\ge\langle u,p\rangle$，故
$$
\langle u,z\rangle-h_C(u)
\le\langle u,z-p\rangle
\le\|u\|\|z-p\|
\le d(z,C).
$$
若 $z\in C$，取 $u=0$，则 $h_C(0)=0$，右端的表达式取到 $0=d(z,C)$。若 $z\notin C$，取 $u=(z-p)/\|z-p\|$。由命题 5.5，$h_C(u)=\langle u,p\rangle$，因此这个单位向量使表达式等于 $\|z-p\|=d(z,C)$。两种情形都找到了取到最大值的向量。

若只取单位向量，考虑 $\mathbb R^2$ 中的闭单位圆盘 $C$ 和圆心 $z=0$。对每个单位向量 $u$，由柯西–施瓦茨不等式，$\langle u,x\rangle\le 1$ 对所有 $x\in C$ 成立，并在 $x=u$ 时取等号。所以 $h_C(u)=1$，表达式恒为 $-1$，而 $d(0,C)=0$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 先证明 $a\mapsto d(a,B)$ 连续。对任意 $a,a'\in E$ 和 $b\in B$，三角不等式给出
$$
\|a-b\|\le\|a-a'\|+\|a'-b\|.
$$
对 $b\in B$ 取下确界，再交换 $a,a'$，得到 $|d(a,B)-d(a',B)|\le\|a-a'\|$。因为 $A$ 非空且紧，该连续函数在 $A$ 中有最小点 $a_0$。因为 $B$ 非空、闭且凸，命题 5.2 给出 $b_0=P_B(a_0)$。记 $\delta=\|a_0-b_0\|$，则对每个 $a\in A$、$b\in B$，
$$
\|a-b\|\ge d(a,B)\ge d(a_0,B)=\delta.
$$
所以 $(a_0,b_0)$ 达到点对距离的下确界。又因 $A\cap B=\varnothing$，$a_0\ne b_0$，故 $\delta>0$。

上式也说明，固定 $b_0$ 时，$a_0$ 是 $A$ 上的最近点，即 $a_0=P_A(b_0)$。分别在 $A$、$B$ 上使用命题 5.2 的投影不等式，得到
$$
\langle b_0-a_0,a-a_0\rangle\le 0,\qquad
\langle a_0-b_0,b-b_0\rangle\le 0
\qquad(a\in A,\ b\in B).
$$
取 $u=(b_0-a_0)/\delta$，$\alpha=\langle u,a_0\rangle$，$\beta=\langle u,b_0\rangle$。第一个不等式给出 $\langle u,a\rangle\le\alpha$，第二个给出 $\langle u,b\rangle\ge\beta$。而 $\beta-\alpha=\delta>0$，故满足定义 5.11 的强分离条件。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 有
$$
P=\tfrac12A+\tfrac14B+\tfrac14C.
$$
因此一组为 $\{P\}$，另一组为 $\{A,B,C\}$，公共点为 $P$。为证唯一性，将四点都附上坐标 $1$；前三个新向量线性无关，因此这四个向量的线性关系空间为一维，由 $(2,1,1,-4)$ 张成。任何两个不交下标组的凸包交点，都可分别写成两组的凸组合。将两式相减，得到一条不全为零的关系，正负系数分别来自两组，系数若为零表示该点未参与组合。但这里任何非零关系的四个系数都不为零，而且符号只有三正一负，或整体反号。所以只能是上述分拆或交换两组。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 在前 $r$ 个坐标所张成的子空间取单纯形 $\operatorname{conv}(0,e_1,\ldots,e_r)$，以它的 $r+1$ 个超面作集合族。删去一个超面，剩下的每个超面都含被删超面所缺的那个顶点，故任何真子族都有交。全交则要求 $r+1$ 个重心坐标全为零，与它们的和为 $1$ 矛盾。

在 $\mathbb R^d$ 中，另取 $x_i\ge0$（$1\le i\le d$）与 $\sum_i x_i\le-1$。全部约束冲突，因为前 $d$ 条使总和非负。若删去总和约束，可取原点；若删去第 $i$ 条坐标约束，可取 $-e_i$。说明任一删一条后的系统仍有解，因而任何真子族仍有解。这是半空间情形的尖锐例子。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 第一个取 $C_n=[n,\infty)$（$n=1,2,\ldots$）。有限多个的交是从最大左端点开始的闭射线，但任意实数都会被足够大的左端点排除。没有一个成员紧，甚至任何有限个成员的交也不紧。

第二个取 $C_0=(0,1]$，另取 $C_n=[0,1/n]$（$n\ge1$）。所有 $C_n$（$n\ge1$）都紧，只有 $C_0$ 不闭。有限个 $C_n$ 的交含零；若还要求落在 $C_0$ 内，取 $1/N$，其中 $N$ 是所选正下标的最大值，即可满足它们。若只选 $C_0$，取 $1$ 即可。可是所有 $C_n$（$n\ge1$）的交仅为 $\{0\}$，再交 $C_0$ 得空。这里紧锚点并不缺，缺的是其余集合的闭性。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 改写为 $-x\le-2,\ -y\le-1,\ 2x+y\le4$。若取非负系数 $(\lambda_1,\lambda_2,\lambda_3)$，左边消失要求 $\lambda_1=2\lambda_3,\ \lambda_2=\lambda_3$。右边于是为 $-2(2\lambda_3)-\lambda_3+4\lambda_3=-\lambda_3$，归一化为 $-1$ 迫使 $\lambda_3=1$。所以唯一归一化证书为 $(2,1,1)$，且确实非负。

只取前两条用 $(2,1)$；取第一条与第三条用 $(2,0)$；取第二条与第三条用 $(0,1)$。所以虽有三项证书，任何两条并不冲突。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 若有这样的非负乘子，把各条不等式乘权相加便得 $\langle c,x\rangle\le\sum_i\lambda_i b_i\le d_0$。反过来，令
$$
K=\operatorname{cone}\bigl((a_1,b_1),\ldots,(a_m,b_m),(0,1)\bigr).
$$
若 $(c,d_0)\in K$，取其非负组合，最后生成元的系数非负，便给出所需的 $\lambda$。若不在 $K$，同定理 6.7 的投影分离，得 $(v,t)$ 使 $\langle v,a_i\rangle+t b_i\ge0$、$t\ge0$、$\langle v,c\rangle+t d_0<0$。当 $t>0$，取 $x=-v/t$，先两类不等式给 $x\in P$，最后一式却给 $\langle c,x\rangle>d_0$。

当 $t=0$，有 $\langle v,a_i\rangle\ge0$、$\langle v,c\rangle<0$。取一个 $x_0\in P$，沿 $x_0-sv$（$s\ge0$）走，所有原约束仍成立，而 $\langle c,x_0-sv\rangle$ 随 $s$ 趋于 $+\infty$，也违反了该不等式在 $P$ 上成立的假设。因此在非空 $P$ 上成立便迫使 $(c,d_0)\in K$。

非空性不能删。例如在平面取约束 $x_1\le0$ 和 $-x_1\le-1$，则 $P=\varnothing$。$x_2\le0$ 在空集上当然成立，但任何原法向的线性组合都没有第二坐标，不能生成它的法向 $(0,1)$，于是不存在这样的乘子。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 记顶点为 $v_i$、权重为 $w_i$，令 $J=\{i:\lambda_i(x)>0\}$。若闭半空间 $H=\{y:\langle a,y\rangle\ge b\}$ 包含 $x$，却不包含任何 $v_i$（$i\in J$），则
$$
\langle a,x\rangle=\sum_{i\in J}\lambda_i(x)\langle a,v_i\rangle<b,
$$
矛盾。所以每个这样的半空间至少收下一个 $J$ 中的顶点，质量不小于 $\min_{i\in J}w_i$。在 $J$ 中取权重最小的顶点 $i_*$，用 $\lambda_{i_*}(y)\ge\lambda_{i_*}(x)>0$ 的半空间，只收下这个顶点并包含 $x$，达到下界。若单纯形在低维仿射空间内，将重心坐标函数延拓为环境仿射函数；只有一个顶点的情形直接得深度 $1$。

三角形外的深度为零。三角形内，深度至少为 $r$ 恰表示重心坐标的正支撑只用权重至少为 $r$ 的那些顶点，故区域是这些顶点的凸包。对于 $r=1/6,1/3,2/5,2/3$，依次得到 $\operatorname{conv}\{A,B,C\}$、$[A,B]$、$\{A\}$ 和空集。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 若 $H$ 是包含 $p$ 的闭半空间，将它绕 $p$ 反射为 $H'$。$H$ 与 $H'$ 的并是整个空间：相对于 $p$ 的一个方向或其相反方向至少满足其中一个半空间条件。对称性使 $\mu(H)=\mu(H')$，于是 $1=\mu(H\cup H')\le2\mu(H)$，给出 $D_\mu(p)\ge1/2$。

对四个等权角点，按命题 7.2，深度至少 $1/2$ 的区域是四个三点凸包的交。分别去掉 $(1,1)$ 和 $(-1,-1)$ 得到约束 $x+y\le0$ 和 $x+y\ge0$；去掉 $(1,-1)$ 和 $(-1,1)$ 得到 $x-y\le0$ 和 $x-y\ge0$。所以交只可能是 $(0,0)$；它是四个三角形的共同点（每个三角形含正方形的一条对角线），也已由对称性知其深度至少 $1/2$。闭半空间 $x\ge0$ 恰含两个角点且包含中心，给出相反的上界，故深度正好 $1/2$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 先在 $\mathbb R^d$ 选一个满维单纯形的 $d+1$ 个顶点，再把 $n$ 个下标尽量均匀地分给这些顶点。具体说，令 $n=q(d+1)+s$，$0\le s<d+1$，给 $s$ 个顶点分配 $q+1$ 个下标，其余分配 $q$ 个。每个顶点至多得到 $\lceil n/(d+1)\rceil$ 个下标。

若候选点不在实际支撑点的凸包内，用严格分离取一个包含候选点但不含任何支撑点的闭半空间，计数为零。若候选点在凸包内，至少一个顶点的重心坐标为正。这种顶点一定分到了下标，因为实际支撑点的凸组合在没有分到下标的顶点处重心坐标恒为零。用重心坐标阈值隔出这个正坐标顶点，就得到一个包含候选点、且只含该顶点下标的半空间。计数不超过所求界。这表明定理 7.4 的整数取整在允许重复点的最坏情形下也不能改好。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 对第 $i$ 种颜色取两个相对面
$$
F_i^0=\{x\in[0,1]^d:x_i=0\},\qquad
F_i^1=\{x\in[0,1]^d:x_i=1\},\quad 1\le i\le d.
$$
各面非空、紧且凸。每种颜色选一个，相当于给每个坐标分别规定 $0$ 或 $1$，留下的唯一立方体顶点属于所选全部面。但是每一整色是两个相对面，交为空。所以即使成员都是紧凸多面体，也不能把定理中的颜色数降低为 $d$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 全部彩虹点组有限。选一组，使其凸包 $C$ 到零点的距离最小，令 $p=P_C(0)$。若 $p=0$，已经达到目标。否则投影判据给
$$
\langle p,y\rangle\ge\|p\|^2\qquad(y\in C).
$$
把 $p$ 写成所选点的凸组合时，任何系数为正的点必取等；一个严格大于的点便会把凸组合的读数推到 $\|p\|^2$ 之上。因此 $p$ 位于所选点中落在超平面 $\langle p,y\rangle=\|p\|^2$ 的那些点的凸包里。这个超平面只有 $d-1$ 维，由第一章 Carathéodory 定理，至多 $d$ 个这样的已选点就够表示 $p$，所以有一色 $j$ 没有用到。

由 $0\in\operatorname{conv}S_j$，能在 $S_j$ 选到 $z$ 使 $\langle p,z\rangle\le0$；否则所有点的内积严格为正，它们的任何凸组合也无法读到零。用 $z$ 替换原先第 $j$ 色的点，新的凸包仍包含 $p$，也包含从 $p$ 到 $z$ 的线段。而
$$
\|p+t(z-p)\|^2-\|p\|^2
=2t(\langle p,z\rangle-\|p\|^2)+t^2\|z-p\|^2<0
$$
对充分小的 $t>0$ 成立，与最小距离的选择矛盾。所以 $p=0$，有一组彩虹点组的凸包包含原点。一般目标点可先平移到原点；这就是 [Bárány 的彩色 Carathéodory 定理](https://www.renyi.hu/~barany/cikkek/9.pdf)的有限点版本。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** $y\ge0$ 时，$x\in[2,4]$ 上的最大值为 $4y$，要求 $y\le1/4$；$y<0$ 时最大值为 $2y<1$，不再施加限制。所以 $S^\circ=(-\infty,1/4]$。再对 $z$ 检查：若 $z<0$，让 $y$ 沿极集趋于 $-\infty$，就会使 $zy$ 超过 $1$；若 $z\ge0$，在极集中的最大值为 $z/4$。所以双极是 $[0,4]$，也是 $\operatorname{conv}(S\cup\{0\})$。平移到 $[-1,1]$ 后，极集的条件变成 $|y|\le1$，得到有界的同一条线段。两种极集不只是差一个平移。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 对方向 $(u,v)$，两个坐标的最大贡献分别是 $2|u|$ 和 $3|v|$，可以在同一个矩形顶点同时达到。所以极体是 $2|u|+3|v|\le1$，顶点为 $(\pm1/2,0),(0,\pm1/3)$。由线性变换法，原矩形是 $T[-1,1]^2$，其中 $T=\operatorname{diag}(2,3)$。单位正方形的极体为 $\operatorname{conv}\{\pm e_1,\pm e_2\}$，再作用 $(T^\mathsf T)^{-1}=\operatorname{diag}(1/2,1/3)$，得出同一组顶点。四点都是极点，因为它们各自在一个带符号坐标方向上是唯一最大点。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 上界 $7$ 对应的法向为 $(3/7,4/7)$，正好是 $e_1,e_2$ 的凸组合，故这一行冗余。原方形中 $3x+4y=7$ 需要 $x=y=1$。换成右端 $6$，点 $(1,1)$ 被排除，所以这一行不可删。等号直线在原方形内的截线端点是 $(1,3/4),(2/3,1)$，整条连接这两点的线段都保留并取等号。

后一种情形的极体由 $\pm e_1,\pm e_2,(1/2,2/3)$ 的凸包给出。前四点分别在方向 $\pm e_1,\pm e_2$ 上唯一最大，新点在方向 $(1,1)$ 上值为 $7/6$，严格超过旧四点在该方向的最大值 $1$。故五点全是顶点，无其他顶点。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 三点仿射独立，且原点是等权重心，三个系数均正，所以原点在内部。极体约束是 $u\le1,v\le1,-u-v\le1$。依次联立各两条有效边界，三组解为 $(1,1),(1,-2),(-2,1)$，都满足余下的一行，且各组两法向线性无关，所以都是且仅是顶点。双极给出
$$
T=\{(x,y):x+y\le1,\ x-2y\le1,\ -2x+y\le1\},
$$
因为向量 $(x,y)$ 与整个 $T^\circ$ 的内积上界只须在其三个顶点核对。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 令 $H=\operatorname{conv}(K^\circ\cup L^\circ)$。这个凸包中的每一点都能写成 $tu+(1-t)v$，其中 $u\in K^\circ,v\in L^\circ,t\in[0,1]$：把凸组合中的两组系数分别归一即可。因两个极体紧，$H$ 是紧集的连续像，亦紧。按定义，$y\in H^\circ$ 当且仅当它分别属于 $(K^\circ)^\circ$ 和 $(L^\circ)^\circ$，也就是 $K\cap L$。对 $H$ 再取一次极，得到所求的交公式。

Minkowski 和的支撑函数满足 $h_{K+L}=h_K+h_L$，因为两个点可以各自挑到让该方向线性函数取最大的位置；故 $(K+L)^\circ=\{y:h_K(y)+h_L(y)\le1\}$。取实线中的 $K=L=[-1,1]$，则两个极体的交仍为 $[-1,1]$，但 $K+L=[-2,2]$ 的极体是 $[-1/2,1/2]$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 分别取 $F$ 的相对内点 $(1,-1,0,0)$ 和 $E$ 的相对内点 $(1,-1,1,0)$。活跃法向分别为 $\{e_1,-e_2\}$ 与 $\{e_1,-e_2,e_3\}$，所以
$$
F^\star=\operatorname{conv}\{e_1,-e_2\},\qquad
E^\star=\operatorname{conv}\{e_1,-e_2,e_3\}.
$$
前者是线段，维数 $1$，后者三点不共线，是维数 $2$ 的三角形。$E\subset F$，但 $F^\star\subset E^\star$，这条对偶边是该三角形的一条边。维数和分别为 $2+1=3$、$1+2=3$，符合四维情形的 $d-1$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 从 $v$ 到底面顶点的四条线段上，$\ell$ 从零升到 $2$，在离 $v$ 四分之一的位置到达 $\ell=1/2$。令底角为 $(\varepsilon,\eta,0)$，其中 $\varepsilon,\eta\in\{-1,1\}$，交点是 $(\varepsilon/4,\eta/4,3/2)$。由定理 9.4 截面正是这四点的凸包，所以它是正方形，尖顶有四条棱而不简单。

对底面的角，可以从四棱锥的约束表看出：$z\ge0,\ \pm x+z/2\le1,\ \pm y+z/2\le1$。这些行恰好描述从底面逐步缩到尖顶的水平正方形；$z\le2$ 已由相反两行相加推出。五行各截出一个面片：一张底方形和四张侧三角形。在 $(1,1,0)$ 处取等的恰是底面和 $x+z/2=1,\ y+z/2=1$ 两张侧面，故该角简单。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 原点在单纯形内部，故 $\alpha_i=\lambda_i(0)>0$。重心坐标都非负正是属于 $P$ 的条件，因此 $\lambda_i(x)\ge0$ 化为 $a_i\cdot x\le1$，其中 $a_i=-w_i/\alpha_i$。$P^\circ$ 是这些点的凸包。第 $i$ 行在所有 $v_j,\ j\ne i$ 上取等，截出一个面片，故由定理 9.2，$a_i$ 是与之对应的顶点。更直接地，取该面片重心，唯有 $a_i$ 在这个方向上内积达到 $1$，因为每个别的重心坐标在那里都正。

由 $\sum_i\lambda_i(x)=1$，比较线性部分得到 $\sum_i w_i=0$，所以 $\sum_i\alpha_i a_i=0$。若 $F=\operatorname{conv}\{v_i:i\in J\}$，那么 $\lambda_j$ 在 $F$ 上恒为零恰好在 $j\notin J$ 时成立。因此 $F^\star=\operatorname{conv}\{a_j:j\notin J\}$，按空凸包为空集的约定，也适用于两个平凡面。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 平移至原点在内部再用定理 9.2，平移不改变面及包含关系。含指定 $k$ 维面的面片，在对偶中恰对应 $F^\star$ 的顶点；这是包含关系反转及「面片对应顶点」的合用。$F^\star$ 的维数为 $d-1-k$，要仿射张成该空间至少需要 $d-k$ 个点。顶点数恰好等于这个下界时，这些点仿射独立，所以对偶面是单纯形；反之亦然。取 $k=d-2$，对偶面是一维闭有限线段，恰有两个端点，从而原来那道脊恰贴着两块面片。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 在乘积 $P$ 上最大化 $u\cdot x+az$ 时，可以独立最大化两项；等号集恰为 $K$ 的最大点集与区间的最大点集的乘积。每个真面都由某次最大化给出，所以顶点是两端各 $n$ 个；棱是两端各 $n$ 条加上 $n$ 条竖棱；面片是两张底面与 $n$ 个侧面。故 $(f_0,f_1,f_2)=(2n,3n,n+2)$，极体按维数反转得到 $(n+2,3n,2n)$。

又 $h_P(u,a)=h_K(u)+|a|$。若 $(u,a)$ 在极体，则 $|a|\le1$；若 $|a|<1$，由正齐次性有 $u/(1-|a|)\in K^\circ$。当 $a\ne0$ 时，可将 $(u,a)$ 写成底面点 $(u/(1-|a|),0)$ 与同侧尖顶 $(0,0,\operatorname{sgn} a)$ 的凸组合，尖顶权重为 $|a|$；当 $a=0$ 时它已经在底面上。若 $|a|=1$，因 $0$ 是 $K$ 的内点，$h_K(u)\ge r\|u\|$ 对某个 $r>0$ 成立，故只能有 $u=0$。底面点与两个尖顶都满足极体不等式，凸性给出反向包含，因而恰得到双锥。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 设 $A=(\prod_i a_i)^{1/d}$、$B=(\prod_i b_i)^{1/d}$，$M=(1-\lambda)A+\lambda B$。盒子组合后第 $i$ 个边长为 $(1-\lambda)a_i+\lambda b_i=M((1-\theta)a_i/A+\theta b_i/B)$，其中 $\theta=\lambda B/M$。加权算术—几何平均给出
$$
(1-\theta)a_i/A+\theta b_i/B\ge(a_i/A)^{1-\theta}(b_i/B)^\theta.
$$
两边对 $i$ 连乘，右边为 $1$，从而组合体积的 $d$ 次方根至少为 $M$。当 $0<\lambda<1$ 时，每项的等号条件恰为 $a_i/A=b_i/B$，且各项正，整体等号当且仅当所有这些条件同时成立，也就是盒子的对应边长具有同一个比例。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 该锥体为底面和尖端的凸包。在 $0\le s\le h$，点可按权重 $s/h$ 从底面走向尖端，所以截面为 $(1-s/h)L+(s/h)\{p\}$（只写横向坐标）。其 $(d-1)$ 维体积是 $(1-s/h)^{d-1}\operatorname{vol}_{d-1}(L)$。再按高度积分：
$$
\operatorname{vol}_d(K)
=\operatorname{vol}_{d-1}(L)\int_0^h(1-s/h)^{d-1}\,ds
=\frac{h}{d}\operatorname{vol}_{d-1}(L).
$$
改变 $p$ 只是在每个高度横向平移切片，故不改变任何截面体积，也不改变总体积。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 组合是 $[0,1-\lambda]\times[0,\lambda]$，面积为 $\lambda(1-\lambda)$。式 (10.3) 的右边为零；左边是面积的平方根，$0<\lambda<1$ 时严格正，端点取等号。若改取 $L=[0,2]\times\{0\}$，与 $K$ 同一直线，组合仍是这条直线内的线段，面积处处为零，于是任意权重等号成立。维数不足的情形不能凭满维盒子的等号条件来判断。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 令 $m=d-1\ge1$。由式 (10.1) 和 $m$ 维的式 (10.3)，
$$
a((1-\lambda)s_0+\lambda s_1)^{1/m}
\ge (1-\lambda)a(s_0)^{1/m}+\lambda a(s_1)^{1/m}
\ge a(s_0)^{(1-\lambda)/m}a(s_1)^{\lambda/m}.
$$
最后用加权算术—几何平均；两边取 $m$ 次方即得所求。单位球在 $|s|<1$ 的截面是半径 $\sqrt{1-s^2}$ 的 $(d-1)$ 维球，所以 $a(s)=\kappa_m(1-s^2)^{m/2}$。对应的根为 $\kappa_m^{1/m}\sqrt{1-s^2}$，其二阶导数是 $-\kappa_m^{1/m}(1-s^2)^{-3/2}<0$，故凹。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 若 $0<r<R$，沿 $0,R$ 之间的线段对凹函数 $\Phi_K$ 取权重 $r/R$，得
$$
\Phi_K(r)-\Phi_K(0)\ge (r/R)(\Phi_K(R)-\Phi_K(0)).
$$
除以 $r$ 即知差商不增。取 $x\in K$，并选 $D$ 使 $K\subset x+DB_d$，则 $x+rB_d\subset K+rB_d\subset x+(r+D)B_d$。两边体积的根分别为 $r\kappa_d^{1/d}$ 与 $(r+D)\kappa_d^{1/d}$，所以 $\Phi_K(r)/r\to\kappa_d^{1/d}$；减去趋零的 $\Phi_K(0)/r$ 不影响极限。对半径为 $a$ 的球，$\Phi_K(r)=\kappa_d^{1/d}(a+r)$，每个差商都等于 $\kappa_d^{1/d}$。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** 投影在原长方形内部的点恰贡献原面积 $ab$。投影在四条开边上的新增块是边长乘厚度 $r$ 的条带，总面积 $2(a+b)r$。四个顶点的外法锥为四个四分之一圆，合计面积 $\pi r^2$。因此
$$
\operatorname{area}(P+rB_2)=ab+2(a+b)r+\pi r^2.
$$
当 $b\downarrow0$，外平行集可取为递减地趋于线段外平行集，面积趋于 $2ar+\pi r^2$。对线段直接核对：两侧组成 $a$ 乘 $2r$ 的长方形，两端是两个半圆，给出相同结果。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** 内部体积为 $abc$。六个面贡献底为各面、厚为 $r$ 的长方体，总为 $2(ab+bc+ca)r$。每条棱的正交法平面内有一个四分之一半径 $r$ 的圆盘，按棱长伸出。长度 $a,b,c$ 的棱各四条，总贡献 $\pi(a+b+c)r^2$。八个顶点的法区各为八分之一球，合为 $4\pi r^3/3$。各块的投影相对面不交，所以
$$
\operatorname{vol}_3(P+rB_3)=abc+2(ab+bc+ca)r+\pi(a+b+c)r^2+\frac{4\pi}{3}r^3 .
$$

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 在顶点 $v$，指向相邻顶点的单位向量 $e_1,e_2$ 夹角为 $\alpha_v\in(0,\pi)$。由两边的支撑半平面，所有 $y-v$ 都在这两条内向边射线张成的凸角内。因此 $u$ 是外法向当且仅当 $u\cdot e_1,u\cdot e_2$ 都不大于零：必要性来自相邻边，充分性来自非负线性组合。单位圆上的两个闭半圆方向区间相交成弧长 $\pi-\alpha_v$ 的外角。乘在 $r^2$ 上的顶点法区面积就是半径一的扇形面积 $(\pi-\alpha_v)/2$。所以 $c_2(P)=\tfrac12\sum_v(\pi-\alpha_v)$，而定理 11.2 给 $c_2(P)=\kappa_2=\pi$，故这些角的和为 $2\pi$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 记 $\delta_\ell=d_{\rm H}(K_\ell,K)\to0$。按第四章 Hausdorff 距离与加球的对应，对每个固定 $r>0$，当 $\delta_\ell<r$ 时有
$$
K+(r-\delta_\ell)B_d
 \subset K_\ell+rB_d
 \subset K+(r+\delta_\ell)B_d .
$$
例如第一包含由 $K\subset K_\ell+\delta_\ell B_d$ 得到。由定理 11.2，左右两端体积是 $K$ 的平行体积多项式在 $r-\delta_\ell$ 与 $r+\delta_\ell$ 的值，均趋于其在 $r$ 的值。故中间体积也收敛。在 $d+1$ 个不同的正半径上同时利用此点，再乘固定 Vandermonde 逆矩阵，得全部系数收敛；没有用到内球或满维假设。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 令 $q(r)=A+P_0r+\pi r^2$。两次求导得到
$$
\frac{d^2}{dr^2}\sqrt{q(r)}
=\frac{2q(r)q''(r)-(q'(r))^2}{4q(r)^{3/2}}
=\frac{4\pi A-P_0^2}{4q(r)^{3/2}}.
$$
因为 $A>0$，分母恒正，故对 $r\ge0$ 凹等价于 $P_0^2\ge4\pi A$。非退化长方形的 $A=ab$、$P_0=2(a+b)$，而 $4(a+b)^2\ge16ab>4\pi ab$（单位圆面积严格小于外接正方形的面积 $4$），所以不能取等号。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** $h+h''=R-(m^2-1)\varepsilon\cos(m\theta)$，故 $|\varepsilon|<R/(m^2-1)$ 保证处处为正，由引理 12.1 给光滑严格凸边界。用 (12.2)，交叉的余弦项积分为零，$\cos^2(m\theta)$ 和 $\sin^2(m\theta)$ 的一圈积分都为 $\pi$，因而
$$
A=\pi R^2+\frac{\pi}{2}(1-m^2)\varepsilon^2 .
$$
若 $m=1$，$h+h''=R$，多出的 $\varepsilon\cos\theta$ 是平移向量 $(\varepsilon,0)$ 在法线上的投影；图形不过是平移原圆盘，所以面积保持 $\pi R^2$。二次型也在这一频率给零贡献。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 两个矩形作 $K+tL$ 后，两个坐标方向的边长分别是 $a+tc,b+td$，故面积为
$$
ab+t(ad+bc)+t^2cd.
$$
与 (12.3) 比较，$2V=ad+bc$。而 $ad+bc\ge2\sqrt{ad\,bc}=2\sqrt{A(K)A(L)}$，等号当且仅当 $ad=bc$，即两矩形的长宽比例相同，恰为正伸缩加平移。若两条边的方向在两个矩形中并没按固定轴对应，不能把实际 Minkowski 和当成这个矩形；本题的轴向假设正用于展开。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 平移不影响混合面积，故可把两线段分别写成 $\{s v:0\le s\le1\}$、$\{s w:0\le s\le1\}$，其中 $|v|=a$、$|w|=b$。$K+tL$ 是由 $v,t w$ 张成的平行四边形（共线时退化），面积 $t|\det(v,w)|=tab|\sin\gamma|$。因此 $V(K,L)=ab|\sin\gamma|/2$。平行时它为零；任一集若为一点，作和只是平移，混合面积也为零。方向不平行时两原集本身虽都没有面积，组合却张开二维地区，只有中间项而没有两个平方项。这不是面积可加，而正是中间混合项存在的含义。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 令 $\ell=s\cos\theta+t\sin\theta$，则 $\ell''=-\ell$。对应 (12.4) 的增量为
$$
\tfrac12\int_0^{2\pi}(\ell h_L-\ell'h_L')\,\mathrm d\theta
=\tfrac12\int_0^{2\pi}(\ell+\ell'')h_L\,\mathrm d\theta=0.
$$
没有新的边界项，因为两个函数都周期。即使 $h_L$ 不光滑，其 Lipschitz 性给弱一阶导数，上式也只是把光滑函数 $\ell'$ 的导数移回去，按弱分部积分同样成立。换用任一变量的平移可由对称性得到。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 真包含给 $h_L\le h_{L'}$，且必有一方向严格；若所有支撑值相同，两集由支撑半空间的表示就应相等。支撑值连续，所以严格发生在一个开角区间上。用弱分部积分将 (12.4) 改写为
$$
2(V(K,L')-V(K,L))=\int(h_{L'}-h_L)(h_K+h_K'').
$$
后一因子处处正，故积分严格为正（只须 $K$ 光滑，$L,L'$ 可不光滑）。若 $K=[0,1]\times\{0\}$，取 $L=[0,1]\times[0,1]$、$L'=[0,2]\times[0,1]$。两种 $K+tL$ 的面积分别为 $(1+t)t$ 和 $(1+2t)t$，它们的一阶系数同为 $1$，给 $V(K,L)=V(K,L')=1/2$。这里增厚只沿着原线段的方向发生，未改变横向宽度。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 两条竖边的外法分别是 $\pm e_1$，各有质量 $b$；两条横边外法分别是 $\pm e_2$，各有质量 $a$。对应两份切方向的投影绝对值分别是 $|\sin\theta|$、$|\cos\theta|$，故
$$
w_K(n_\theta)=b|\sin\theta|+a|\cos\theta|.
$$
这也可直接算：把矩形看成水平、竖直两线段的 Minkowski 和，正交投影保持这种相加，两个区间长度分别为 $a|\cos\theta|,b|\sin\theta|$。由全部质量求周长为 $2(a+b)$；积分 $w_K$ 在一半圈，两个绝对值的积分都为 $2$，同样得到 $2(a+b)$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** $h_W=a|\cos\theta|+b|\sin\theta|$。由 $e_2\cdot\tau_\theta=\cos\theta$、$e_1\cdot\tau_\theta=-\sin\theta$ 与 (13.3)，
$$
P_W(K)=2a\,w_K(e_2)+2b\,w_K(e_1).
$$
给定 $A(K)=A$，$A(W)=4ab$，故 (13.5) 给 $P_W(K)\ge4\sqrt{abA}$。等号充要条件为 $K=v+sW$，其中 $s=\sqrt{A/(4ab)}$，即边长 $2as,2bs$ 的轴向矩形及其平移。这些图形把两轴跨度代入上式，确得最小值。$a=b$ 时四分之一圈旋转仅将同一个方形换到同样的位置，不产生新的取向。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 恒宽 $c$ 意味着 $w_K(n_\theta)=c$，由 (13.3) 周长为 $\pi c$。取 $W=B_2$，(13.5) 给 $A(K)\le(\pi c)^2/(4\pi)=\pi c^2/4$，等号由定理只对圆盘成立，半径是 $c/2$。作为严格例，令
$$
h(\theta)=c/2+\varepsilon\cos(3\theta),\qquad 0<|\varepsilon|<c/16.
$$
由 $h+h''=c/2-8\varepsilon\cos(3\theta)>0$，它确为光滑严格凸体的支撑函数；$\theta+\pi$ 处的余弦反号，故宽度为 $c$。但公式 (12.2) 给面积 $\pi c^2/4-4\pi\varepsilon^2$，严格小于圆盘。因而恒宽不会强制面积达到上界。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 令 $g=h_K-h_L$。相等测度给每份光滑周期 $\psi$ 都有 $\int g(\psi+\psi'')=0$。取 $\psi=1$，得 $g$ 的常数系数为零；取 $\cos(m\theta)$、$\sin(m\theta)$，除 $m=1$ 外，系数均被乘一个非零的因子 $1-m^2$，所以也全为零。由 Fourier 完备性和 $g$ 连续，$g=s\cos\theta+t\sin\theta$ 在所有角度成立。这个差恰是平移，故由支撑函数唯一性得结论。总周长相等只要求两测度的总质量相同，不能恢复各角度的分布，例如半径 $1$ 的圆盘和边长 $\pi/2$ 的方形都有周长 $2\pi$，前者的测度连续，后者集中在四个方向。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 若方形轴向摆放，两个轴跨度都是 $2$，由例题公式 $P_W(K)=2(2+2)=8$。转过 $\pi/4$ 后，顶点在两轴的正负方向上，距中心 $\sqrt2$，故每个轴跨度都是 $2\sqrt2$，于是 $P_W(K)=8\sqrt2$。两种图形由刚性旋转联系，面积均为 $4$、通常周长均为 $8$，自然不能区别取向。$W$ 没有随 $K$ 一同旋转，所以其法向代价固定；第一个取值也正是 $2\sqrt{A(W)A(K)}=8$，第二个严格偏大。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 设线段方向为 $e$。方向 $u$ 的宽度是 $L|\langle e,u\rangle|+2a$，因为把球加到线段后，二者的宽度相加。球面上沿固定轴的坐标 $z=\langle e,u\rangle$ 在 $[-1,1]$ 上均匀（参数化的球带面积是 $2\pi\,dz$），故 $|z|$ 的平均为 $1/2$。于是 $\overline w=L/2+2a$、$C=\pi L+4\pi a$。几何上 $K+tB$ 是同一直线段外包半径 $a+t$ 的圆柱及两个半球，体积为 $\pi L(a+t)^2+4\pi(a+t)^3/3$，其中 $t^2$ 系数也恰为 $\pi L+4\pi a$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 每种棱长 $a,b,c$ 各出现四次，外法向夹角都是 $\pi/2$。代 (14.2) 得 $C=\tfrac12\cdot4(\pi/2)(a+b+c)=\pi(a+b+c)$。在方向 $u$，盒子的宽度为 $a|u_1|+b|u_2|+c|u_3|$，各绝对坐标的球面平均同为 $1/2$，所以 $\overline w=(a+b+c)/2$。再乘 $2\pi$ 得相同的 $C$，核对了球面平均的归一化。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 设 $v$ 是四个列出的顶点之一。其余三个顶点 $w$ 都满足 $\langle v,w\rangle=-1$，而 $\langle v,v\rangle=3$，故与 $v$ 相对的面的外单位法向是 $-v/\sqrt3$。任两个不同面的外法向点积为 $-1/3$，所以每条棱的外二面角都是 $\arccos(-1/3)$。缩放到棱长 $L$ 不改该角，六条棱贡献 $C=\tfrac12\cdot6 L\arccos(-1/3)=3L\arccos(-1/3)$。用 (14.4) 得 $\overline w=3L\arccos(-1/3)/(2\pi)$。不能把这里的外角替换成 $\arccos(1/3)$，后二者互为补角。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** $(K+sB)+tB=K+(s+t)B$。在 (14.1) 中以 $s+t$ 代入，$C(K)(s+t)^2$ 的 $t^2$ 贡献是 $C(K)$，最高项 $\frac{4\pi}{3}(s+t)^3$ 的 $t^2$ 贡献为 $4\pi s$，其余两项没有贡献。故 $C(K+sB)=C(K)+4\pi s$。另一方面，每个方向的宽度增加 $2s$，平均宽度也增加 $2s$；按 (14.4) 得到同样的增量。两种计算都只用紧凸性。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 支撑点的正交分解和放入一个半径 $t$ 的球这两个步骤与维数无关，仍有 $\rho_t(u)=t+h_K(u)+O(1/t)$ 一致成立（若原点不在 $K$，先平移）。把它代进极坐标体积 $\frac1d\int_{S^{d-1}}\rho_t(u)^d\,d\sigma$，前两项为 $\kappa_d t^d+t^{d-1}\int h_K\,d\sigma$，余项为 $O(t^{d-2})$。与 Steiner 多项式比较，即得该系数。由对映保持测度，$\int h_K=\frac12\int (h_K(u)+h_K(-u))$，所以它等于 $d\kappa_d\,\overline w(K)/2$。取球检验时正好是 $d\kappa_d R$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 在线段自身的一维空间里，加上半径 $t$ 的一维球只是把两个端点各外移 $t$，故长度是 $L+2t$。由 $\kappa_1=2,\kappa_0=1$ 可读出 $V_0=1,V_1=L$；命题 15.1 说明嵌入更高维后这些不变，且其余各维读数为零。若分成长度 $a,L-a$ 的两段（$0<a<L$），交集是一点，其 $V_0=1,V_1=0$。于是在维数一上为 $L+0=a+(L-a)$，在维数零上为 $1+1=1+1$，更高各阶都是零。交集那一点若漏算，零阶就会不对。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 在二维中平行面积为 $\pi(R+t)^2$，由归一化得 $V_0=1,V_1=\pi R,V_2=\pi R^2$，进入三维后还添 $V_3=0$。故
$$
\operatorname{vol}_3(K+tB_3)=2\pi R^2t+\pi^2Rt^2+\frac{4\pi}{3}t^3 .
$$
若 $z$ 为与圆片垂直方向上的球面坐标，$z$ 在 $[-1,1]$ 均匀，方向宽度为 $2R\sqrt{1-z^2}$。因此平均宽度为 $R\int_{-1}^1\sqrt{1-z^2}\,dz=\pi R/2$，且 $C=2\pi\overline w=\pi^2R$，与所得二次系数相同。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 取 $p(t)=t^3+3t$ 和 $q(t)=t^3+2t^2+2$。两者系数非负、最高系数都是一，但 $p$ 的一次系数 $3$ 大于 $q$ 的一次系数零。差 $q-p=2t^2-3t+2=2(t-3/4)^2+7/8$ 始终为正。此例只否定一般多项式的逐点比较蕴含系数阶梯比较；并未把这些多项式实现为有包含关系的两个凸集的平行体积，故不是内在体积单调性的反例。后者需要额外凸几何论证。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 第十四章给平均宽度 $w=(a+b+c)/2$。固定 $w$ 就固定三条边长的和 $2w$；算术–几何平均给 $abc\le(2w/3)^3$，且恰在 $a=b=c$ 时取等。所以盒子族最优是正方体，体积 $8w^3/27$。同宽的球半径为 $w/2$，体积为 $\pi w^3/6$；由 $27\pi>48$，后者严格更大。这里比较的是沿所有方向的统一平均，不是单独把三条轴向宽度报成球的直径。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 设 $L=(K+(-K))/2$。支撑函数满足 $h_{-K}(u)=h_K(-u)$，故 $h_L(u)=(h_K(u)+h_K(-u))/2=w/2$ 对所有单位方向成立。由支撑函数唯一性，$L=(w/2)B_d$。又 $\operatorname{vol}(-K)=\operatorname{vol}(K)$，Brunn–Minkowski 给 $\operatorname{vol}(L)^{1/d}\ge \operatorname{vol}(K)^{1/d}$，即得到 (15.3)。若 $K$ 已关于某点 $b$ 中心对称，平移为 $K-b$ 后其支撑函数是偶函数，也就恒等于 $w/2$。所以 $K$ 本身是以 $b$ 为心的球；不能仅由常宽就把一般未对称的 $K$ 读成球。

</div>

## 第十六章

[返回本章习题](16_john_ellipsoid_and_contact_certificates.md#习题)

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 按例 16.3，单位立方体的 John 椭球是 $B$。由定理 16.1 的仿射相容性，所求椭球就是 $c+LB$，体积 $|\det L|\,|B|$。但第 16.1 节的「形状矩阵」专指对称正定的表示，因此不能将非对称的 $L$ 当作这个形状；正确矩阵是 $(LL^\top)^{1/2}$。用极分解 $L=(LL^\top)^{1/2}O$，且 $OB=B$，可见它描述的是同一椭球。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 令 $V$ 的第 $i$ 列为 $\sqrt{a_i}u_i$，令 $w=(\sqrt{a_1},\ldots,\sqrt{a_{n+1}})^\top$。证书给 $VV^\top=I_n$ 和 $Vw=0$，所以 $V$ 秩为 $n$，其核正是 $w$ 张成的一维空间。$V^\top V$ 为投影到该核的正交补的正交投影（它对称且平方等于自身），因此
$$
V^\top V=I_{n+1}-\frac{ww^\top}{n},
$$
这里 $|w|^2=\sum a_i=n$。比较对角元得 $a_i=1-a_i/n$，即 $a_i=n/(n+1)$。比较非对角元，得到 $\sqrt{a_i a_j}\langle u_i,u_j\rangle=-\sqrt{a_i a_j}/n$；所有权重正，可约去因子得 $-1/n$。这也说明最少 $n+1$ 个方向的证书，其方向必构成正单形。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 因 $K=-K$，反射送一个最大内接椭球到另一个，唯一性迫使该椭球反射不变，故其中心是原点。用居中线性映射归一化为球仍保留 $K=-K$。在归一化的接触集中，$u$ 与 $-u$ 同时出现，且矩阵 $u u^\top$ 相同。由证书已有 $I_n$ 是这些矩阵的非负组合。在 $\operatorname{Sym}_n$ 内用定理 16.2 末尾的线性相关消元，可只留不超过 $n(n+1)/2$ 个这样的矩阵。若某个矩阵的系数为 $a$，分别在其两反足点给权 $a/2$，矩阵和不变，向量和逐对抵消。因此只需所称数量的反足对。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 令 $P$ 为该真子空间的正交补投影，设它的秩为 $r>0$。选 $0<\varepsilon<r/n$，令 $H=P-\varepsilon I$，则 $\operatorname{tr}H=r-n\varepsilon>0$。每个接触方向有 $Pu=0$，故 $u^\top H u=-\varepsilon<0$。沿形状 $I+tH$ 扰动，定理 16.2 的一致支撑估计保证充分小的 $t>0$ 时仍内接；其正交补长轴变长、原子空间方向略缩，且体积增加。若只取 $H=P$，在接触集一阶量为零，邻近接触集的支撑余量可能比新增的量更小。具体地，在平面取 $h(\theta)=1+\epsilon\sin^4\theta$、$0<\epsilon<1/3$，则 $h+h''=1+\epsilon(12\sin^2\theta\cos^2\theta-3\sin^4\theta)>0$，是第 12 章所述的凸体支撑函数，接触点为 $\pm e_1$。只把 $e_2$ 轴伸长为 $q>1$ 会给支撑 $\sqrt{1+(q^2-1)\sin^2\theta}$，在小的非零 $\theta$ 下新增为二阶而 $h-1$ 为四阶，从而不再内接。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 各 $u_j$ 均在单位球上，同时满足六条支撑不等式并在相应一条取等号，故都是接触点。它们成反足对，一阶和为零；在二阶矩阵的四个位置分别求和，$\sum\cos^2(j\pi/3)=\sum\sin^2(j\pi/3)=3$，$\sum\cos(j\pi/3)\sin(j\pi/3)=0$。所以每点取权 $1/3$ 时矩阵和为 $I_2$。定理 16.2 给单位圆为最大内接椭圆，面积 $\pi$。

</div>

## 第十七章

[返回本章习题](17_sharp_ellipsoid_rounding_and_loewner_duality.md#习题)

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 将单位正方形通过 $L=\operatorname{diag}(a,b)$ 变成给定矩形。单位正方形的 John 椭圆为 $B$、Löwner 椭圆为 $\sqrt2\,B$。由仿射相容性，矩形的两枚椭圆分别为
$$
\frac{x_1^2}{a^2}+\frac{x_2^2}{b^2}\le1,\qquad
\frac{x_1^2}{a^2}+\frac{x_2^2}{b^2}\le2 .
$$
后一枚以同一中心放大前者 $\sqrt2$ 倍，面积放大两倍。若 $a\ne b$，后一枚的两个半轴 $\sqrt2\,a,\sqrt2\,b$ 不等，不能是圆；由定理 17.2 的唯一性，不存在与其同体积而同样外包的平面圆。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 四个向量的和为零、不同向量内积为 $-1/3$，所以用定理 17.1 的正单形计算，每点权为 $3/4$ 给接触证书，John 椭球就是单位球。该四面体的顶点是 $-3u_i$：每个都满足三个独立支撑等式和第四条严格不等式，且四顶点的凸包等于所定义的交（可用重心坐标 $\lambda_i=(1-\langle x,u_i\rangle)/4$ 核对）。坐标置换和同时变号任意两坐标保持四面体。Löwner 椭球唯一，故中心是这些变号的公共固定向量，即零；其形状矩阵在这些操作下不变。变号迫使每个非对角元为零，而置换迫使三个对角元相同，所以它是球。含四个长度皆为 $3$ 的顶点的最小居中球半径为 $3$，故 Löwner 椭球为 $3B$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 写 $x=(a u_1,b u_2)$，其中 $|u|\le1$。对向量 $y$，$\langle x,y\rangle$ 的最大值为 $\sqrt{a^2y_1^2+b^2y_2^2}$，由 Cauchy–Schwarz 并取 $u$ 沿 $(ay_1,by_2)$ 方向得到。因此 $E^\circ=\{y:a^2y_1^2+b^2y_2^2\le1\}$。两面积为 $\pi ab$ 与 $\pi/(ab)$，乘积为 $\pi^2$。对原点对称的凸体，唯一的最优内外椭球都居中，故这个倒数关系总能用；极体反向保留包含关系，对外包取最小面积等同于在极体内对内包取最大面积。非居中时不能只用本题写出的两个半轴关系。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 支撑函数在单位方向上为 $\max(1,r|u_1|)$，所以接触要求 $|u_1|\le1/r$。若球是 John 椭球，证书第一对角元给 $1=\sum_i a_i(u_i)_1^2\le n/r^2$，故 $r\le\sqrt n$。反过来，若 $r\le\sqrt n$，对每个 $j=2,\ldots,n$ 取下面四个向量：
$$
u=\pm\frac1{\sqrt n}e_1\ \pm\sqrt{\frac{n-1}{n}}\,e_j,
$$
两个符号独立选择。它们的第一坐标绝对值为 $1/\sqrt n$，故都接触。每点给权 $n/[4(n-1)]$；逐对符号抵消使一阶和与所有二阶非对角项为零。第一坐标二阶权和为一，其余每个坐标从自己的四个点贡献一，所以矩阵和为单位阵。这就是证书，球最优。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 令 $t_i=\langle x,u_i\rangle$。因 $|x|=n$，证明定理 17.1 中对 $(1-t_i)(t_i+n)\ge0$ 的加权和必为零，且所有 $a_i>0$，故各项都为零，即 $t_i$ 只能取 $1$ 或 $-n$。若两组总权重分别为 $A_+$ 和 $A_-$，取迹和一阶和给
$$
A_++A_-=n,\qquad A_+-nA_-=0.
$$
所以 $A_-=n/(n+1)$，$A_+=n^2/(n+1)$。负向的等号还意味着 $u_i=-x/n$（对单位向量达到 Cauchy–Schwarz 下界），因此这一组的几何方向实际上只有一个，若证书里重复列出，也可合并权重。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 常数项与两种一阶谐波的乘积积分为零，而 $\cos(k\theta)$ 与它们也正交，所以两项合起来满足平衡。令 $A_k=\varepsilon/(1-k^2)$，则
$$
h(\theta)=R+A_k\cos(k\theta),\qquad
h+h''=R+\varepsilon\cos(k\theta).
$$
这个 $h$ 没有一阶谐波，且 $h+h''>0$，故是定理 18.1 给出的归零支撑函数。用式（12.2），常数与 $\cos(k\theta)$ 的交叉项积分为零，平方项积分为 $\pi$，得到
$$
A(K)=\frac12\int_0^{2\pi}h(h+h'')\,\mathrm d\theta
=\pi R^2-\frac{\pi\varepsilon^2}{2(k^2-1)} .
$$
固定平均半径时，这种非零的高阶法向起伏将面积从圆盘的值往下拉。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 平衡条件写成 $(1,0)+(0,2)+\lambda n_\alpha=0$，因此 $\lambda=\sqrt5$，$n_\alpha=(-1,-2)/\sqrt5$；这个方向在第三象限，故 $\alpha=\pi+\arctan2$ 模 $2\pi$。依 $0,\pi/2,\alpha$ 的次序旋转法向 $90^\circ$，再乘各自边长，得到边向量 $(0,1),(-2,0),(2,-1)$。从 $(0,0)$ 出发依次相加，得到顶点 $(0,0),(0,1),(-2,1)$ 并回到起点。前两边垂直且长分别为一和二，面积等于 $1$。其它实现仅能平移这一个三角形。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 两个原子的加权法向和为 $(a-b,0)$，所以实现的充要条件是 $a=b$。若同为零，唯一的归零图形是原点。若 $a=b>0$，取垂直线段 $\{(0,y):|y|\le a/2\}$，其支撑函数为 $(a/2)|\sin\theta|$，在 $0,\pi$ 处各有大小 $a$ 的导数上跳，故表面积测度为给定的两原子。该线段长度为 $a$；由唯一性，不可能另有内部非空的图形实现同一份数据。若 $a\ne b$，即便允许退化也不能实现。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 若 $K=2p-K$，其平移 $K-p$ 关于原点对称，因而有 $h_{K-p}(\theta+\pi)=h_{K-p}(\theta)$。由（13.1），$S_{K-p}$ 在半转下不变，且它等于 $S_K$。式（18.2）中 $\theta$ 与 $\theta+\pi$ 的积分贡献相反，故 $s(K-p)=0$ 和 $s(K)=p$。

反之，若 $\mu$ 半转不变，则 $K_\mu$ 反射到 $-K_\mu$ 后的表面积测度仍为 $\mu$，且归零条件保持，因为其支撑函数变成 $h_{K_\mu}(\theta+\pi)$。定理 18.1 对归零代表的唯一性给出 $-K_\mu=K_\mu$。任何平移后的恢复图形也关于其平移中心对称。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** Minkowski 和的支撑函数是 $h_{K_\mu}+h_{K_\nu}$，且这两项的两个一阶谐波都为零。对它施加 $1+\partial_\theta^2$ 得 $\mu+\nu$；归零恢复的唯一性于是给 $K_{\mu+\nu}=K_\mu+K_\nu$。对 $c\ge0$，$cK_\mu$ 的支撑函数为 $ch_{K_\mu}$，同理得 $K_{c\mu}=cK_\mu$，即便 $c=0$ 也成立。

例如 $\mu=a(\delta_0+\delta_\pi)$ 恢复垂直方向长 $a$ 的线段，$\nu=b(\delta_{\pi/2}+\delta_{3\pi/2})$ 恢复水平方向长 $b$ 的线段。两者的和为 $[-b/2,b/2]\times[-a/2,a/2]$，当 $a,b>0$ 时有内部。其外法向为水平的两条边确实长 $a$，其余两条长 $b$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 将三个角逐个代入，得
$$
G(0)=-1/(4\pi),\qquad G(\pi)=1/(4\pi),\qquad G(\pi/2)=1/4 .
$$
余弦项在一周的积分为零，而对第二项分部积分，
$$
\frac1{2\pi}\int_0^{2\pi}(\pi-t)\sin t\,\mathrm dt
=\frac1{2\pi}\bigl[-(\pi-t)\cos t\bigr]_0^{2\pi}=1.
$$
这里分部积分剩下的余弦积分为零。对常密度 $R$ 卷积，一周的积分与中心角无关，得到归零支撑函数 $h(\theta)=R$，由半空间刻画可知恢复半径 $R$ 的圆盘。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 耦合可以把每份质量 $a$ 沿同向的角差 $\alpha$ 移动，所以代价至多 $2a|\alpha|$。由于 $|\alpha|\le\pi/2$，所有跨两对方向的运输距离或者是 $|\alpha|$，或者是 $\pi-|\alpha|\ge|\alpha|$。耦合搬的总质量为 $2a$，故 $W_1=2a|\alpha|$。

由定理 18.1，两恢复集是半长 $a/2$、各向法向垂直的归零线段。每条线段上一点向另一条所在直线作垂直投影，投影长度不超过该点离中心的距离，因而落在目标线段内。对于距中心 $s$ 的点，距离等于 $s|\sin\alpha|$，两个方向的最大值都在端点，故
$$
d_{\mathrm H}(K_\mu,K_\nu)=\frac a2|\sin\alpha|.
$$
特别在 $\alpha=0$ 两式均为零，角度很小时两种误差均是一阶量，但尺度系数不同。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 对任意光滑周期试验函数 $u$，分部积分给 $|\int u(\theta)\cos(k\theta)\,\mathrm d\theta|\le k^{-1}\int|u'|\,\mathrm d\theta$。一般连续试验可一致逼近为光滑周期函数，而 $|\cos(k\theta)|\le1$ 使逼近误差全体一致有界，故这些积分也趋零。这就是弱收敛。另一方面，直接换元并用周期性得到
$$
\int_0^{2\pi} |R\varepsilon\cos(k\theta)|\,\mathrm d\theta=4R|\varepsilon|,
$$
不会趋零。按练习 18.1 或直接求解方程，$h_{K_{\mu_k}}-h_{K_\mu}=\frac{R\varepsilon}{1-k^2}\cos(k\theta)$；由支撑函数匀差公式，距离精确为 $R|\varepsilon|/(k^2-1)$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** $\pi/4$ 是 $0,\pi/2$ 的中点，式（19.3）两系数同为 $\sin(\pi/4)/\sin(\pi/2)=1/\sqrt2$；$5\pi/4$ 在 $\pi,3\pi/2$ 之间也一样。因此四个网格点各有质量 $a/\sqrt2$，总质量由 $2a$ 增至 $2\sqrt2\,a$，新增 $(2\sqrt2-2)a$。四个法向轴向且边长相等，推论 18.2 给边长 $a/\sqrt2$ 的正方形，其归零代表以原点为中心。原来的两方向只在一个直径的两端，恢复图形必是线段；分配后法向不再集中于任何单一的相反方向对，所以获得内部。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 记网格宽度 $\Delta=2\pi/N$。一网格点由左右各一段获得质量，因为两侧权重积分按反射相同，每份为
$$
\frac{R}{\sin\Delta}\int_0^\Delta\sin t\,\mathrm dt
=R\,\frac{1-\cos\Delta}{\sin\Delta}
=R\tan(\Delta/2).
$$
故各点总质量为 $2R\tan(\pi/N)$。线段首尾按相等转角和相等长度闭合，或者由归零恢复的唯一性与旋转数据看出，所得是以原点为中心的正 $N$ 边形。把中心、某边中点与其相邻顶点连起来，得到直角三角形；中心角为 $\pi/N$，对边长 $R\tan(\pi/N)$，故邻边即内切圆半径为 $R$。从中心到顶点的距离是 $R\sec(\pi/N)$。

圆盘包含在多边形内，且顶点离它最远：多边形各点都在经过顶点的外接圆盘内。因此其 Hausdorff 距离恰为 $R(\sec(\pi/N)-1)$。展开偶函数 $\sec$ 在零处的二阶项，得 $R\pi^2/(2N^2)+O(N^{-4})$，这个均匀圆盘的例子比通用估计的一阶误差更小。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 写 $I_i=[a_i,b_i]$，按 $b_1\le\cdots\le b_n$ 排序，右端点相同的顺序任意。若 $j>i$ 且 $I_j$ 与 $I_i$ 相交，则 $a_j\le b_i\le b_j$，所以 $I_j$ 必含 $b_i$。加上本来就含 $b_i$ 的 $I_i$，这一点至多容纳 $q$ 个区间，因此 $I_i$ 之后与它相交的区间至多有 $\min(q-1,n-i)$ 个。求和得到
$$
\sum_{i=1}^{n}\min(q-1,n-i)=(q-1)n-\binom q2.
$$
取 $I_i=[i,i+q-1]$，任一点的相应起点只能是长度 $q-1$ 的闭区间内的整数，故至多在 $q$ 个区间中；而 $i<j$ 时相交当且仅当 $j-i\le q-1$，上述逐项上界都取到。$q=1$ 时这族就是 $n$ 个不同单点，给出零对。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 每个七元组中的四个共点集合提供 $\binom43=4$ 个好三元组；在所有七元组中数这个配对，每个固定的好三元组被计 $\binom{77}{4}$ 次。由（20.2）比例至少为 $\binom43/\binom73=4/35$。这里 $n=80,d=2$，把比例代入（20.1），得到
$$
2+\left\lceil\frac{4\cdot78}{35\cdot3}\right\rceil=2+\left\lceil\frac{312}{105}\right\rceil=5.
$$
因此有一个点同时属于至少五个集合。输入中只直接保证了在任意七个里能找到四个；第五个来自许多七元窗口共用少量证人的约束。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 只要抽到两种不同集合，交集即为空；而同一非空集合重复取交集，交集仍是它本身。故好事件恰为三个下标同型，概率为
$$
(1/2)^3+(1/3)^3+(1/6)^3=\frac{27+8+1}{216}=\frac16.
$$
平面中 $d+1=3$，推论给覆盖权至少 $(1/6)/3=1/18$。由于集合两两不交，任一点最多取得一份权重，而第一集合中任一点取得 $1/2$，故精确最大值为 $1/2$；这也显示通用定量下界不是每个例子的精确答案。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 对三元组 $i<j<k$，交集若存在，就是 $(k,i+4)$，因此恰在 $k-i\le3$ 时为好。固定最小下标 $i$，其余两个从随后至多三个下标中选；于是好组三元组共
$$
\sum_{i=1}^{8}\binom{\min(3,8-i)}2=5\cdot3+1=16,
$$
其中可选下标不足两个时计零。好小组比例为 $16/\binom83=2/7$，定理保证 $2+\lceil(2/7)\cdot6/3\rceil=3$。任一点 $x$ 只属于满足 $x-4<i<x$ 的区间，开区间长度四最多容四个整数起点；$x=4.5$ 确在区间 $1,2,3,4$ 中，故精确最大值为四。若 $k=i+4$，两端相等且都不属于开区间，不会留下一个共同端点。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 取 $k$ 个带不同下标的同一单点集合 $\{0\}$，另 $n-k$ 个各取一个非零点且两两不同。最大深度显然为 $k$。由于 $d+1\ge2$，只要一个好组用上后一类下标，它就还要与另一个不同的点相交，不可能；所以好组恰是前 $k$ 个下标中的 $\binom k{d+1}$ 组。置 $r=d+1$ 固定而 $k=\lfloor n/2\rfloor$，则
$$
\frac{\binom kr}{\binom nr}=\prod_{j=0}^{r-1}\frac{k-j}{n-j}\longrightarrow 2^{-r}>0,
\qquad \frac kn\longrightarrow\frac12 .
$$
故在这个比例保持正数的例子里，连略多于一半的覆盖深度也不能从相交样本比例推出，更不用说几乎全体。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 有 $m$ 个点在 $z$ 的左边，另 $m$ 个点在右边，而且没有样本点等于 $z$。线段经过 $z$ 当且仅当其两个端点分居两侧，故挑选左右各一个产生 $m^2$ 条，每条凭左右次序只数一次。全部闭线段是 $\binom{2m}{2}=m(2m-1)$ 条，所以比例是 $m/(2m-1)$。这也给出 $m=1$ 的正确退化边界：唯一的线段必经过 $z$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 在平面 $r=3$，中心点在每个含它的闭半空间内至少有 $\lceil54/3\rceil=18$ 个样本下标。每个凸包经过中心点的抽出组最多有三个下标；总共抽出至少十八个下标以后才可能停止，所以至少有 $\lceil18/3\rceil=6$ 个互不相交的组。任取三个组分别视为三色，可以从各色各取一个而使三个点的凸包含中心点。由下标可反推组选，故至少是 $\binom63=20$ 个不同的三元组。计数的对象是下标组，而非正面积的三角形；共线甚至重合并不会使凸包中的包含关系失效。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 每个圆周点都是极点：过它的切线是支撑线，圆上其他点全在这条切线的一侧且不在切线上。阈值是 $m=24/4=6$。若取十八个或更少，选六个未取点并令 $C$ 为其凸包。被选的任一圆周点因极端性不能落入这六点的凸包，所以 $C$ 含至少六点却没有标记。若标记取十九个，仅有五个漏选；任何包含六个样本点的凸集必含一个标记。于是十九既必要又足够。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 把点依次写作 $x_1<\cdots<x_n$，取下标为 $m,2m,\ldots,qm$ 的点作标记，其中 $q=\lfloor n/m\rfloor$。任何含至少 $m$ 点的区间包含一段连续的 $m$ 个下标，其中必有一个 $m$ 的倍数，故这 $q$ 点足够。另一方面，对 $j=1,\ldots,q$ 取闭区间 $[x_{(j-1)m+1},x_{jm}]$。它们两两隔着正长间隙且每个含恰 $m$ 点，所以必须分别命中。即便标记可放在原样本之外，一点也不能同时命中两个这样的区间，至少仍需 $q$ 个。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 有理权重时，令 $N_0$ 为公分母，把位置 $x_i$ 按其权重 $w_i$ 复制为 $N_0w_i$ 个下标。任一凸集的样本比例恰为其原质量，所以定理 21.2 适用。一般权重取非负总和为一的有理向量 $(v_i)$，使 $\sum_i|w_i-v_i|<\varepsilon/2$；例如对前若干个坐标向下取整到同一细分，再把剩余量归给最后一个坐标。对任一凸集 $C$，两种质量之差的绝对值至多是这个统一误差，故 $w(C)\ge\varepsilon$ 时有 $v(C)>\varepsilon/2$。先对有理向量用阈值 $\varepsilon/2$ 得到一个网，同一个网即对所有原质量达标的凸集有效，无需让各次所得网取极限。特别可用的上界是 $\left\lceil\beta_d^{-1}(4/\varepsilon)^r\right\rceil$。

</div>

## 第二十二章

<div data-mb-solution="ch22-sol01" data-mb-for="ch22-ex01">

**解。** $r=2$ 时 $T_1(v)=v,T_2(v)=-v$，唯一分块条件是
$$
\sum_{i\in I_1}\lambda_i\widehat p_i-\sum_{i\in I_2}\lambda_i\widehat p_i=0.
$$
将前一组的系数记为正、后一组的记为负，读出末坐标为系数和零，读出前面的坐标是这些系数的仿射关系。反之，给定非零关系 $\sum_i a_i\widehat p_i=0$，末坐标保证 $\sum_i a_i=0$，所以正、负系数都出现。按符号分组（零系数可随意分组），取 $\lambda_i=|a_i|/\sum_j|a_j|$。此时矩阵等式恢复，质量总和是 $1$，两组各占一半。对 $d+2$ 个点这样一个非零关系由提升向量的线性相关得到，正是 Radon 的分组证明。

</div>

<div data-mb-solution="ch22-sol02" data-mb-for="ch22-ex02">

**解。** 令 $I_1=\{0,e_1+e_2,-e_1-e_2\}$、$I_2=\{e_1,-e_1\}$、$I_3=\{e_2,-e_2\}$，以写出的向量代表相应下标。给 $0$ 权重 $1/3$，给 $\pm e_1,\pm e_2$ 各权重 $1/6$，给 $\pm(e_1+e_2)$ 权重零。三组提升和都是 $(0,0,1/3)$，所以两块差都为零；权重总和为 $1$。零权重的两个样本仍留在 $I_1$。如果另选凸组合，从原点两侧的那条对角线取平均也可以；合法的证书不止一套。

</div>

<div data-mb-solution="ch22-sol03" data-mb-for="ch22-ex03">

**解。** 三个重心坐标为 $b_0=1-x-y$、$b_1=x$、$b_2=y$，其欧氏 Lipschitz 常数分别为 $\sqrt2,1,1$。取 $0<\delta\le 1/(3\sqrt2)$；对于任何原标签不是 $i$ 的样本，$b_i$ 在其原顶点处为零，移动在开球内后 $b_i<1/3$。因为每个原顶点只有两份标签，在任何三组分法中，至少一组不含该标签。若公共点 $q$ 存在，这组给 $b_i(q)<1/3$。三个标签各给一个约束，求和得到 $1=\sum_i b_i(q)<1$，矛盾。

</div>

<div data-mb-solution="ch22-sol04" data-mb-for="ch22-ex04">

**解。** 经过中心的任意直线所界定的闭半平面，在圆上切出长度为半个圆周的闭弧。从弧的起点往前，第一顶点在小于 $2\pi/5$ 的角距离内，之后再多 $2\pi/5$ 就到第二顶点；总距离小于 $4\pi/5<\pi$。任何包含中心的闭半空间至少包含这样一个以中心为边界的平行半空间，因此深度至少为 $2$。另一方面，中心不是样本点，也不在任意两个样本之间的线段上：圆的一条弦经过中心当且仅当它连接对径点，而正五边形没有对径顶点。于是每个凸包含中心的组至少要三个样本，两个不相交组至少要六个，而一共只有五个。

</div>

<div data-mb-solution="ch22-sol05" data-mb-for="ch22-ex05">

**解。** 把各组的权重和为 $1$、各组加权位置等于同一个未知向量 $q$ 写成线性方程。系数和常数项都是有理数。由所给实解，先将其中所有零权重固定为零，剩余权重在该实解处严格为正。对此有理系数系统作 Gauss 消元，可将所有实解写成一个有理特解加若干个有理向量的实线性组合。用足够接近的有理系数近似所给实解中的系数，便得到仍满足精确线性等式、仍保有各严格正权重的有理解。恢复固定的零权重，得到同一分组中的有理公共点与有理权重。

</div>

## 第二十三章

<div data-mb-solution="ch23-sol01" data-mb-for="ch23-ex01">

**解。** 三组为 $I_1=\{1,4,7,10\}$、$I_2=\{2,5,8,11\}$、$I_3=\{3,6,9\}$。任意前缀中三组的次数差不超过 $1$，且第三组的前缀次数不比另两组多。当 $b=3$ 时，成本为 $3+L_a-L_3\ge3$；当 $b=1,2$ 时，成本为 $4+L_a-L_b\ge3$。所以由切口判据容忍两次。若删除 $2,6,9$，第二组最小值升到 $5$，第三组只剩 $3$，二者的凸包已经分离；这还是所有组非空的失败例子。

</div>

<div data-mb-solution="ch23-sol02" data-mb-for="ch23-ex02">

**解。** 每组有三点。切过 $k$ 个点时，$L_1-L_2$ 若 $k$ 偶数为 $0$，若 $k$ 奇数为 $1$。两个有序对的成本分别为 $3+(L_1-L_2)$ 与 $3-(L_1-L_2)$，故偶数切口两者均为 $3$，奇数切口为 $4,2$。全局最小成本为 $2$，所以最大容错数是 $1$。例如在编号 $1$ 后切开，删去第一组还在右边的 $3,5$ 就会把第一组压在第二组左侧。

</div>

<div data-mb-solution="ch23-sol03" data-mb-for="ch23-ex03">

**解。** 在一维，批次法使用 $(t+1)(2r-1)$ 点，减去精确阈值 $r(t+2)-1$ 得 $t(r-1)$。因 $r\ge2$，当且仅当 $t=0$ 时相同。平面上 $d=2,r=3,t=1$ 的批次法用两个独立批次，每批 $(3-1)(2+1)+1=7$ 点，总数 $14$ 足够。这个论证不给 $14$ 的必要性。

</div>

<div data-mb-solution="ch23-sol04" data-mb-for="ch23-ex04">

**解。** 只删一项后，每组至少剩一项，且非空组的凸包均为 $\{0\}$；删去同组的两项就使该组空，所以最大容错数为 $1$。若编号时把第一组的两项排在前，形式上切在第二与第三项之间，令 $a=2$、$b=1$，会得到 $L_2+R_1=0$。但不存在一个实数切口使前两项的坐标严格小于它而后两项的坐标严格大于它；它们全在同一点。真实切口只能在零的左方或右方，两种切口的最小成本都是 $2$，与实际容错数一致。

</div>

<div data-mb-solution="ch23-sol05" data-mb-for="ch23-ex05">

**解。** 两组为 $\{1,3,5\}$ 和 $\{2,4\}$。从删去 $1$ 到删去 $5$，依次得到共同区间
$$
[3,4],\quad \{4\},\quad [2,4],\quad \{2\},\quad [2,3].
$$
它们都非空（不删时共同区间也是 $[2,4]$），故这套分组耐删一次。第二、第四种情形的共同点不同，所以这些集合的总交为空，不能预先选同一个交点。批次法同样只断言每次删后至少有一个未被碰到的批次；删不同点可能使不同批次幸存，而各批的原公共点本来就不必相同。

</div>


## 第二十四章

<div data-mb-solution="ch24-sol01" data-mb-for="ch24-ex01">

**解。** 每个顶点子集都是单纯形的面，边界只漏掉具有 $d+1$ 个顶点的全体，故 $F(y)=(1+y)^{d+1}-y^{d+1}$。代入得 $h(t)=(1-t^{d+1})/(1-t)=1+t+\cdots+t^d$。若不扣掉全体，就多出一个高于边界维数的面，变换甚至不会给出这个 $d$ 次多项式；若删掉空面，则少掉 $F$ 的常数项，改成 $h(t)-(1-t)^d$，尤其 $h_0$ 不再是 $1$。链环交替和中使用的那个空面项也会丢失。

</div>

<div data-mb-solution="ch24-sol02" data-mb-for="ch24-ex02">

**解。** 三角面有三个顶点，按照 24.2 节，链环是维数为 $4-3-1=0$ 的球面，两个顶点恰分别对应添一个顶点得到的两个四面体面片。每个四面体有四个三角面，双计数得到 $2f_2=4f_3$。边界同胚于 $S^3$，所以 $f_0-f_1+f_2-f_3=0$。用 $f_2=2f_3$ 消去它，推出 $f_3=f_1-f_0$，再回代得到 $f_2=2(f_1-f_0)$。这里不需要反算 $h$，但局部用到的仍是链环球面。

</div>

<div data-mb-solution="ch24-sol03" data-mb-for="ch24-ex03">

**解。** 任一真面是某个非零线性函数 $u\cdot x$ 的最大值面；最大值 $\max_i |u_i|$ 为正，不可能同时在相反的两个点上达到。反过来，给每个选中的坐标分配取值 $1$ 的符号，令 $u_i$ 为选中点的符号，未选坐标置零，则最大值恰在选中的顶点达到。这些点来自不同坐标轴，线性独立，因而所成面是单纯形。每条轴对面计数贡献「不选」或「选正/负顶点」三个选项，于是 $F(y)=(1+2y)^d$；代换后
$h(t)=(1-t)^d(1+2t/(1-t))^d=(1+t)^d$。

</div>

<div data-mb-solution="ch24-sol04" data-mb-for="ch24-ex04">

**解。** 令 $\ell_\tau\le0$ 与各 $\ell_G\le0$ 给出 $P$ 的面片不等式，其中 $\ell_\tau(w)>0$、$\ell_G(w)<0$。任意来自 $w$、通向 $P$ 的线段，穿过 $\ell_\tau=0$ 时仍满足所有其余不等式，因此越界部分属于以 $\tau$ 为底、以 $w$ 为顶的锥。原来除 $\tau$ 之外的面片仍被各自的等号面截出。对 $\tau$ 的每个余维一面 $R$，记另一块含它的原面片为 $G$（链环有两个顶点）；仿射式
$$
\ell_G-\frac{\ell_G(w)}{\ell_\tau(w)}\ell_\tau
$$
在 $P$ 上非正，在且仅在 $R$ 上取零，并在 $w$ 处取零，故 $\operatorname{conv}(w,R)$ 是新面片。锥在 $\tau$ 外侧只有这些侧面；在 $\ell_\tau=0$ 上的完整 $\tau$ 已无支撑性。所有原来的低维真面仍在未被去掉的面片中（$\tau$ 的任一真面落在它的一条棱面 $R$ 里），新的低维面恰是把 $w$ 加到 $\tau$ 的真子面上得到的。由此
$$
\Delta F(y)=-y^d+y\big((1+y)^d-y^d\big),
\qquad
\Delta h(t)=\frac{t-t^d}{1-t}.
$$
所求即 $t+\cdots+t^{d-1}$。$d=4$ 时从单纯形的 $(5,10,10,5)$ 出发，顶点多 $1$、棱多 $4$、三角面多 $6$、四面体面片净多 $3$，得 $(6,14,16,8)$，对应 $h$ 向量 $(1,2,2,2,1)$。

</div>

<div data-mb-solution="ch24-sol05" data-mb-for="ch24-ex05">

**解。** 每个子集都在复形内，所以 $F(y)=(1+y)^3$，代换得 $h(t)=1$。在长度 $d+1=4$ 的数据中，这是 $(1,0,0,0)$，不对称。取一条边 $\tau$，其链环只有空面和剩下的一个顶点，所以左侧交替和为 $1-1=0$；(24.3) 若仍成立，应是 $(-1)^{3-2}=-1$。圆盘边的链环只有一侧，并不是具有两个顶点的 $S^0$，正是这里破坏了证明。

</div>

## 第二十五章

<div data-mb-solution="ch25-sol01" data-mb-for="ch25-ex01">

**解。** 若两根在 $s_i,s_j$（$i<j$），乘积 $(s-s_i)(s-s_j)$ 在开区间 $(s_i,s_j)$ 内为负、外侧为正。所有未选点在同一侧只有两种可能：里面没有未选点，即 $j=i+1$；或者外面没有未选点，即 $i=1,j=n$。这给 $n$ 条边，故 $F(y)=1+ny+ny^2$，代换得 $h(t)=1+(n-2)t+t^2$，也符合 (25.3)。

</div>

<div data-mb-solution="ch25-sol02" data-mb-for="ch25-ex02">

**解。** 设遗漏 $i<j$，夹在它们之间的 $j-i-1$ 个位置全为已选，故合法当且仅当 $j-i$ 为奇数。一奇一偶的遗漏对有 $3\cdot3=9$ 种；每对确定一个不同面片。平方多项式给出任意两个顶点的支撑棱，所以 $f_0=6,\ f_1=\binom62=15$。由 (24.6)，$f_2=2(15-6)=18,\ f_3=15-6=9$，后者与遗漏计数一致。$h_1=6-4=2$，$h_2=15-3\cdot6+6=3$，对称后为 $(1,2,3,2,1)$。

</div>

<div data-mb-solution="ch25-sol03" data-mb-for="ch25-ex03">

**解。** 每个不接触端点的连续已选段必须有偶数长度。总共只选三个点，故至少选了一个端点。若只选一个端点，删去该点后的两个必须相邻：它们要么与该端点同处一个长为三的段，要么另成一个长为二的内部段；否则有奇数内部段。若两个端点都选，第三点也必须与一个端点相邻，以免出现孤立内部段。故一定可写成一个端点加一个不含该端点的相邻对。反之这种集合中的内部已选段全部为偶数，确为面片。第一种有 $n-2$ 个，第二种也有 $n-2$ 个；若有重复就必须同为 $\{1,n-1,n\}$ 和 $\{1,2,n\}$，这只可能在 $n=3$，而此处 $n\ge4$。总数 $2(n-2)$，正是 (25.4) 取 $k=1$ 的值。

</div>

<div data-mb-solution="ch25-sol04" data-mb-for="ch25-ex04">

**解。** 一个面必包含在某个面片里；对这里的四维循环多胞体，每个面片由两个互不相交的循环相邻对组成。$2,4,6$ 中任意两者都不循环相邻，故在这种配对中，每一者只能与这三点以外的顶点配对，而面片里最多只有一个额外顶点。这不可能。因此三角面不存在；三条边却由二阶邻性保证。相反 $\{2,3,4\}$ 是面片 $\{2,3,4,5\}$ 的子集，后者用相邻对 $(2,3),(4,5)$ 即可见证。

</div>

<div data-mb-solution="ch25-sol05" data-mb-for="ch25-ex05">

**解。** 取 $k=3$，式 (25.3) 给前四项 $\binom{2+i}{i}$，即 $1,3,6,10$。靠对称补齐为 $(1,3,6,10,6,3,1)$，总和为 $30$，也是 $\binom63+\binom52$。对于四个顶点形成的三维面，用 (24.2) 取 $j=4$ 得
$$
f_3=\binom64+3\binom53+6\binom42+10\binom31+6\binom20
=15+30+36+30+6=117.
$$
四个顶点的总组合数为 $\binom94=126$，所以有 $9$ 组不是面。使用「四个顶点」而非「四维面」在此很重要：四个仿射无关点只张成一个三维单纯形。

</div>


## 第二十六章

[返回章末习题](26_power_diagrams_lower_subdivisions_and_hidden_sites.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 三角形三个抬升点的唯一仿射平面为 $z=2x+2y$，在 $p$ 的底点处高为 $2$。$\|p\|^2=1/2$，故阈值为 $1/2-2=-3/2$。临界时 $h(p)=2$，在式 (26.1) 中依次与三个角点比较，得到
$$
x+y\ge2,\qquad 3x-y\le2,\qquad -x+3y\le2
$$
（此处 $(x,y)$ 是待比较的中心）。后二式相加给 $x+y\le2$，故三式取等且 $x=y=1$。临界胞腔只有 $(1,1)$，四点幂相同。权重全零时 $h(p)=1/2$，三条不等式变成
$$
x+y\ge\tfrac12,\qquad 3x-y\le\tfrac72,\qquad -x+3y\le\tfrac72 .
$$
分别令每对边界等号成立，并核查第三条不等式，得到三顶点 $(1,-1/2)$、$(-1/2,1)$ 与 $(7/4,7/4)$。由三条非平行直线围成的有界三角形，正是所求胞腔。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 新高度为 $h_i'=h_i-2b\cdot p_i-\gamma$，同一底点 $x$ 的每组凸组合高度都恰少 $2b\cdot x+\gamma$，故 $g'(x)=g(x)-2b\cdot x-\gamma$。支撑平面只一起减去该仿射函数，等号点集不变，剖分因而不变。配方还给出
$$
\pi_i'(c)=\pi_i(c+b)-2b\cdot c-\|b\|^2-\gamma .
$$
右边最后三项和指标无关，所以 $c$ 在新胞腔中当且仅当 $c+b$ 在旧胞腔中，平移量是 $-b$。原点的旧胞腔为 $x\le1,\ y\le1$；新胞腔则为 $x\le0,\ y\le3$。也可直接将新权重 $3,7,-5$ 代入式 (26.1)，得到同样的两条半平面。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 由于 $p_i$ 是 $D$ 的顶点，它不在其他点的凸包内。严格分离给向量 $u$，使 $u\cdot p_i>u\cdot p_j$ 对每个 $j\ne i$。对 $c=Ru$ 有
$$
\pi_j(c)-\pi_i(c)=h_j-h_i+2R\,u\cdot(p_i-p_j).
$$
每个线性项的系数为正，所以让 $R$ 大于 $0$ 和有限个数 $(h_i-h_j)/(2u\cdot(p_i-p_j))$ 的最大值，所有差便严格为正。有限个连续严格不等式在该中心的小邻域内仍成立，故 $V_i$ 有内部。权重改变有限的截距，不会改变所选方向上严格增加的比较项。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 第四点 $p=(1,0)$ 的高度是 $1-(-1)=2$。由式 (26.1)，与原点比较得 $x\ge1$，与 $(2,0)$ 比较得 $x\le1$，与 $(0,2)$ 比较得 $-2x+4y\le2$。所以
$$
V_p=\{(1,y):y\le1\}.
$$
它是射线，不是单点；每个这样的中心至少与两个横轴端点并列，在射线端点 $(1,1)$ 又与第三个角点并列。这条射线上的并列位置虽有无穷多个，仍没有任何严格独占位置。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 固定任意四点，其 lift 共面当且仅当这四行 $(p_{i,1},p_{i,2},h_i,1)$ 的行列式为零。这个行列式是四个高度的线性函数，且任取一行第三列展开的余子式对应其余三个底点的有向面积，不为零。因此对每组四点，共面的高度落在一个真超平面里。有限组得到有限超平面；选一个不平行于其中任何一张的方向，就能沿该方向在任意小间隔内避开有限个坏参数。这样所得下剖分的二维区域不能含四个等号点，因此是三角形。

对每个希望保留的严格可见点，预选一个使其独占的中心。令 $\delta>0$ 是这些有限个中心上获胜点与各竞争点的最小幂差；若没有要保留的点，后半题无需约束。所有高度变化的绝对值小于 $\delta/3$ 时，任一差改变不足 $2\delta/3$，获胜者仍严格获胜。因此在小到这样的同时仍可避开共面超平面。

</div>

## 第二十七章

[返回章末习题](27_regular_triangulation_cones_of_convex_polygons.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 交点是正方形中心，在每条对角线上都对应两端权重各 $1/2$。设 $h(p)=\|p\|^2-w(p)$，则
$$
2\Delta=h(b)+h(d)-h(a)-h(c)=w(a)+w(c)-w(b)-w(d),
$$
因为两对角点的平方范数和相等。故若 $w(a)+w(c)>w(b)+w(d)$ 则选 $ac$；若反向严格不等则选 $bd$；若相等，四个抬升点共面，投影下剖分只有一块正方形，不带专门选出的对角线。只令 $w(a)=2$ 时 $\Delta=1>0$，所以选 $ac$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 取 $G=\max(0,3y-x)+\max(0,2y-3x)$，两条对角线上的折差恰为 $1$。逐个顶点代入，第一项的取值为 $(0,0,0,7,6)$，第二项为 $(0,0,0,0,4)$，所以高度向量为
$$
(h(a),h(b),h(c),h(d),h(e))=(0,0,0,7,10).
$$
平方范数向量是 $(0,4,10,13,4)$，减去高度就得到权重 $(0,4,10,6,-6)$。折差均严格正，故下剖分确为三个三角形 $abc,acd,ade$，而不是把两块碰巧同平面的三角片合并后所得的较粗剖分。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 写 $q=(2t,2t)=(3(1-s),s)$，则 $s=2t$ 且 $2t=3-6t$，解得 $t=3/8,\ s=3/4$，交点 $(3/4,3/4)$。因此
$$
\Delta=\tfrac14 h(b)+\tfrac34 h(d)-\tfrac58 h(a)-\tfrac38 h(c).
$$
四个高度代入给 $\Delta=-1/4$，所以取 $bd$。可独立算两个平面：$abd$ 的平面为 $z=1+\tfrac23x+y$，在 $c$ 处只给 $13/3<5$；$bcd$ 的平面为 $z=\tfrac45x+\tfrac75y+\tfrac35$，在 $a$ 处只给 $3/5<1$。两片对侧顶点都严格在各自平面上方，验证所选剖分。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 与给定折差相应的高度函数为 $G=2\max(0,2y-3x)$，五顶点高度依次为 $(0,0,0,0,8)$。折差在 $ac$ 上为零，故 $abc$ 与 $acd$ 合并为四边形 $abcd$；折差在 $ad$ 上严格正，故三角形 $ade$ 仍单独成片。在四边形中，$ac$ 与 $bd$ 的交点是 $(2,2/3)$，在 $bd$ 上的 $b$ 系数为 $7/9$。降低 $h(b)$ 为 $-\varepsilon$，只使 $\Delta$ 降到 $-7\varepsilon/9<0$，所以 $bd$ 取代 $ac$。$ad$ 在墙上已严格凸，且折差对高度连续，故足够小的 $\varepsilon$ 不改变 $ad$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 原扇形有四个依次邻接的三角形 $abc,acd,ade,aef$。第一种情形的前两个零折差把前三个三角形连成 $abcde$；$ae$ 仍有正折差，所以 $aef$ 保持单独。第二种情形的零折差分别连接第一、第二片及第三、第四片，给出两个四边形 $abcd$ 和 $adef$，它们沿 $ad$ 相邻但不合并。由折差坐标是线性同构，六边形的高度商空间有三维，两类都令两个独立坐标等于零并令第三个严格正，所以各为该空间内一个一维开射线。

</div>

## 第二十八章

[返回章末习题](28_gkz_area_vectors_and_polygon_secondary_polytope.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

每个三角片面积 $1/2$；有对角线端点的坐标是 $1$，另外两点各 $1/2$。故两向量依次为 $(1,1/2,1,1/2)$ 和 $(1/2,1,1/2,1)$，凸包是一条非退化线段，维数为一。与 $(0,2,1,3)$ 配对得 $7/2$ 与 $11/2$，于是 $ac$ 取极小。正方形中心两端各给一半权，$bd$ 的插值高度 $(2+3)/2$ 比 $ac$ 的 $(0+1)/2$ 大 $2$；因正方形面积为一，式 (28.4) 正给分值差 $2$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

叉积公式给 $\mathcal A_{abc}=3,\mathcal A_{acd}=1,\mathcal A_{abd}=3/2,\mathcal A_{bcd}=5/2$，总面积 $4$。于是旧向量为 $(4,3,4,1)$，新向量为 $(3/2,4,5/2,4)$。对高度配对分别为 $34$ 和 $63/2$，新减旧为 $-5/2$。对角线交点在 $ac$ 上参数 $3/8$（从 $a$ 指向 $c$），在 $bd$ 上参数 $3/4$（从 $b$ 指向 $d$）；两边值为 $25/8$ 和 $5/2$，故 $\Delta=-5/8$，乘面积 $4$ 仍是 $-5/2$。两种方法都选 $bd$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

可逆仿射变换保留线段、不交性和三角剖分，按原标签与变换后的剖分一一对应。每片的面积乘 $|\det L|$，同一个顶点收集的全部面积也乘该常数；取凸包后仍是同样的倍数。平移不影响面积，反转方向只改变有向面积的符号，我们用的是绝对面积。给定 $L$ 的矩阵上三角，对角为 $2,-3$，故倍数为 $6$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

三角形依序 $123,134,145$ 的面积为 $1,7/2,2$。累加得 $\Phi=(13/2,1,9/2,11/2,2)$，坐标和 $39/2$。加权横坐标为 $2+27/2+11=53/2$，纵坐标为 $9/2+33/2+4=25$，分别也是 $3\int_P x\,dx\,dy$ 与 $3\int_P y\,dx\,dy$；每片对积分贡献其面积乘三顶点相应坐标之和再除以三。故向量同高度的配对为 $2(53/2)-25+39/2=95/2$。换剖分仍由 (28.1) 积同一仿射函数，故不是只有这套扇形剖分才得到此值。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

固定一套 $T$ 并分别翻它的每条内边 $e$。假设使 $\langle h,\Phi(T_e)-\Phi(T)\rangle=0$。由 (28.4) 这迫使每个局部 $\Delta_e(h)=0$，所以每条内边折差均为零。相邻两片的仿射延拓相等，沿连通邻接图传递到全体三角片，故 $H_{T,h}$ 是一张仿射平面，给出所求函数。三角形本无内边，唯一片的平面已足够。反向由 (28.1) 立即成立，因此没有额外的不可见高度方向。

</div>

## 第二十九章

[返回章末习题](29_associahedron_face_products_and_trees.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

五对可同时出现的对角线可依序写成 $\{ac,ad\},\{ad,bd\},\{bd,be\},\{be,ce\},\{ce,ac\}$；末尾再连回开头。五边形的内对角线只有 $ac,ad,bd,be,ce$；每条恰与另外两条兼容，列出的五对即是全部。相邻两套共享一条对角线、只翻另一条，所以次级多胞体是五边形。固定 $ad$ 给唯一的一维面，它的两端是首两套剖分；对应切割的一块是 $(a,b,c,d)$ 这张四边形，另一块为 $ade$，只有前者能翻。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

跨过恰一个顶点的短对角线有 $6$ 条，各切出三角形和五边形；连接对顶的长对角线有 $3$ 条，各切出两个四边形。所以有 $9$ 个余维一面；前六个各有 $5$ 个顶点，后三个各为两个线段的积，有 $4$ 个顶点。全部顶点—余维一面关联数为 $6\cdot5+3\cdot4=42$，而每个顶点是一套剖分，恰固定 $6-3=3$ 条内对角线，因此恰在三个余维一面内。得顶点数 $42/3=14$。每个顶点连三条棱，棱有两个端点，故棱数 $14\cdot3/2=21$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

小块的顶点依次为 $(1,2,3,4)$、$(4,5,6,7)$、$(1,4,7,8)$，三块都是四边形。定理 29.2 给三条非退化线段的仿射直积，即三维平行六面体。可对各线段选左、右端点，得 $2^3=8$ 顶点；选一条让它自由，另外两条各定一个端点，得 $3\cdot2^2=12$ 棱；选一个因子置于一个指定端点，另两条自由，得 $3\cdot2=6$ 个余维一面。它的维数也等于 $8-3-2=3$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

若没有达到扇形，在 $p_1$ 的相邻顶点按边界位置列成序列，其中包含 $p_2,p_m$。必有相邻的两个邻点 $a,b$ 之间的原边界弧含至少一个尚不邻接 $p_1$ 的顶点，否则已经全邻接。三角剖分在 $p_1$ 周围的连续两条邻边之间恰是一张面 $p_1ab$。$ab$ 不是原边界边，其另一侧三角形为 $abc$，第三顶点 $c$ 落在这段原边界弧上，故还不是 $p_1$ 的邻点。翻掉 $ab$ 换成 $p_1c$，使内对角线的计数增加一而不删任何已有的 $p_1$ 内边。反复得到 $m-3-d$ 次的路径。每次翻边至多增加一条此类内边，故没有更短路径。任意两套分别走向同一个扇形，并反向拼接后一段，得距离至多 $2(m-3)$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

$1,2,4,5$ 在原边界交替出现，故 $p_1p_4$ 与 $p_2p_5$ 相交于内部，两面交为空。$p_1p_3$ 与 $p_1p_4$ 只共端点；交面固定二者。这切出三角形 $(1,2,3)$、$(1,3,4)$ 和四边形 $(1,4,5,6)$，由 (29.3) 维数为 $6-3-2=1$，由 (29.2) 是一个线段，有两个顶点，对应在最后一块选四边形的任一对角线。

</div>

## 第三十章

[返回章末习题](30_zonotope_faces_and_hyperplane_arrangements.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

前两条线段相加为 $[0,3]\times\{0\}$，所以 $Z=[0,3]\times[0,1]$。写 $\xi(x,y)=ax+by$，实际超平面是 $a=0$、$b=0$（前两指标给相同的 $a=0$）。四串为 $(---),(++-),(+++),(--+)$，对应 $(0,0),(3,0),(3,1),(0,1)$。令 $\xi=y$ 时符号为 $(0,0,+)$，前两条整段都暴露，第三条取终点，所得为上边 $[0,3]\times\{1\}$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

三个符号依次看 $a,b,a+b$。六个可能串 $(---),(+--),(+-+),(+++),(-++),(-+-)$ 依次给 $(0,0),(1,0),(2,1),(2,2),(1,2),(0,1)$，用 (30.1) 把正号向量相加即可。若 $a,b$ 都正则和必正，都负则和必负，故另外的 $(++-),(--+)$ 不可能。若 $a,b$ 异号，通过使任一绝对值更大，两种和的符号各能实现。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

删除任一平面后，三独立线性式可作新坐标，三个坐标平面给八室。限制到被删除的平面，其余三个平面切出三条互异过原点的直线（任意三原法向独立保证互异）；各给两条射线，总共六室，故插回后 $8+6=14$。直接代 (30.4) 得 $2[\binom30+\binom31+\binom32]=14$，结果一致。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

在 $E^\ast=E_1^\ast\oplus E_2^\ast$ 下，每条第一组超平面为第一因子的超平面乘整个第二因子，第二组反之。因此区域是两个因子区域之积，顶点数由定理 30.1 相乘。对任意选出的超平面子集，其交是两组各自交的直积，所以维数相加，选取条数也相加。将 (30.3) 的求和按两组分开即得 $\chi_{\mathcal A}=\chi_{\mathcal A_1}\chi_{\mathcal A_2}$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

前两个坐标方向所张成的平面内， $(1,0,0),(0,1,0),(1,1,0)$ 构成两维排列的三条中央直线，选一条的交维数一、任意两条交为零。故该两维多项式为 $q^2-3q+3-1=q^2-3q+2$。第三坐标的原点排列给 $q-1$，乘起来得 $(q-1)(q^2-3q+2)$。代 $q=-1$ 乘 $(-1)^3$ 得 $12$。几何上它是六边形乘线段。四条一般位置三维向量会给 $14$；这里第一、第二和第四条在一个平面中已有依赖，不能套一般位置计数。

</div>

## 第三十一章

[返回章末习题](31_zonotope_extrusion_steiner_and_gram_volumes.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

三个二元行列式的绝对值都是一，故面积为三。一次 Gram 长度是 $1,1,\sqrt2$，由 (31.4) 的二维情况，周长为 $2(2+\sqrt2)$。于是 (31.2) 给外扩大面积 $3+2(2+\sqrt2)r+\pi r^2$：线段长度项乘一维球的体积二，空组项乘二维球面积 $\pi$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

三个坐标向量成的行列式为一，斜向量和任选两个坐标向量的行列式绝对值也是一，因此体积为 $1+3=4$。三对坐标轴贡献的 Gram 面积各一；斜向量和某一轴成对时，面积各为 $\sqrt{3\cdot1-1^2}=\sqrt2$，总面积即 $2(3+3\sqrt2)$。四个单向量的长度和为 $3+\sqrt3$，空集系数为一，所以体积多项式是 $4+2(3+3\sqrt2)r+\pi(3+\sqrt3)r^2+\tfrac{4\pi}{3}r^3$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

没有三元组，矩形的三维体积为零。一个两元组的 Gram 面积为 $ab$，两个一元组的长度和为 $a+b$，空组值一，故邻域体积为 $2ab\,r+\pi(a+b)r^2+\tfrac{4\pi}{3}r^3$。$r^2$ 项读的是一维内在体积（本例为 $a+b$），并不要求原几何体在三维有正体积。几何上沿矩形四边的边缘各加半圆截面的柱体，它们合起来就给这一项。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

在任取的 $n-1$ 条边中，若含圈，沿圈的有符号边向量之和为零；若无圈，既有 $n-1$ 条边，便恰好连通，是一棵树。对树删掉第 $n$ 个坐标，边向量矩阵的行列式为 $\pm1$：沿一片不是顶点 $n$ 的叶子展开只剩该边的 $\pm1$，再归纳删叶。删坐标的逆是 $x\mapsto(x,-\sum_i x_i)$，其 Gram 矩阵为 $I+\mathbf1\mathbf1^{\mathsf T}$，特征值为 $n$ 及 $n-2$ 个一，故将 $(n-1)$ 维体积乘以 $\sqrt n$。于是每棵树贡献 $\sqrt n$，每个相关元组贡献零，(31.3) 即给所求。边向量再乘 $w_e$ 时，每棵树的行列式体积多乘 $\prod_{e\in T}w_e$，因此体积是 $\sqrt n$ 乘加权生成树总权。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

令 $K$ 为其余线段之和。对 $t>0$，$\pi_{tv}K=\pi_vK$，由 (31.1) 体积为 $\operatorname{vol}_d K+t\,\|v\|\operatorname{vol}_{d-1}(\pi_vK)$，$t=0$ 时也成立。所以斜率等于方向长度乘阴影的 $(d-1)$ 维体积；若改按 (31.3)，只是把含指定向量的各项乘 $t$。斜率可在 $K$ 低维时为正，例如三维中 $K$ 是水平的单位正方形且 $v$ 是竖直单位向量，投影面积为一，体积恰从零按 $t$ 增长。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

环境贡献 $t^2$，三条线贡献 $-3t$。两条竖线互不相交，没有该对子项；水平线分别与两条竖线相交，各贡献一个常数一。三线无公共点，所以得到
$$
 \chi(t)=t^2-3t+2=(t-2)(t-1).
$$
在任一保持 $0\ne1$ 的有限域内，$x$ 有 $q-2$ 种选择，$y$ 有 $q-1$ 种选择。逐坐标相乘得同一个多项式。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

两点互异且没有共同解，所以 $\chi(t)=t-2$。特征二中 $2=0$，两个方程给出同一点，实际补集大小为 $q-1$。对二方程系统，其系数矩阵只有一列 $(1,1)^\mathsf T$，秩仍为一；增广矩阵
$$
 \begin{pmatrix}1&0\\1&2\end{pmatrix}
$$
原本秩二，约化后却降到秩一。因此原来无解的交变成有解，是增广秩发生变化，而不是两条法向量的秩发生变化。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

在 $H=\{x=0\}$ 上，$x=1$ 没有交痕。$y=0$ 和 $x=y$ 都给同一个点 $(0,0)$，$y=1$ 另给 $(0,1)$。因此限制排列是直线上的两个点，$\chi_{\mathcal A^H}(t)=t-2$。由 (32.2) 反求删除多项式：
$$
 \chi_{\mathcal A\setminus H}(t)=
        (t-2)(t-3)+(t-2)=(t-2)^2.
$$
虽然后一个式子恰等于四条方格线的多项式，但这里剩下的四线里含一条对角线，几何排列不是原方格。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

有限域补集要求 $n$ 个坐标值两两不同。对足够大的好素数，顺序选择给 $q(q-1)\cdots(q-n+1)$ 种，故无限多个代值确定了 $\chi_{\mathcal A}(t)=t(t-1)\cdots(t-n+1)$。共同方向是所有满足 $v_i-v_j=0$ 的向量，恰为 $(1,\ldots,1)$ 张成的直线。多项式前面的 $t$ 因子可看成是这一自由方向所贡献的。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

两组中任选两张不同的线都恰有一点相交，所以共同的前几项为 $t^2-3t+3$。第一组的三方程不能同时成立，因而没有三线交项。第二组原点同时满足三个方程，故再贡献一个符号为负、维数零的项，变成 $t^2-3t+2$。法向量只给交的可能维数，判定是否为空还需右端常数。

</div>

[返回第三十二章习题](32_affine_hyperplane_arrangements_and_finite_field_counts.md#习题)

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

由第三十二章习题可知 $\chi(t)=t^2-3t+3$。秩为二，环境也为二，故总室数是 $\chi(-1)=7$，有界室数为 $\chi(1)=1$。区域 $x>0,y>0,x+y<1$ 恰为三条边围成的开三角形，确是有界室，因此唯一。其余六室均至少在一条方向上无界。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

在 $x=y$ 上令共同坐标为 $t$。限制只去掉 $t=0,1$，于是三室是 $t<0$、$0<t<1$、$t>1$，只有中间一室有界。方格原先有 $3\cdot3=9$ 个室，一个有界；加对角线不改变秩。故由 (33.1)、(33.6)，总室数增加三（到十二），有界室数增加一（到二）。从图形看正是对角线同时切开两个远处的外室以及中间方格。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

单线给 $-mt$，至少两条线的交全是中心点，贡献符号和
$$
 \sum_{k=2}^m(-1)^k\binom mk=m-1.
$$
因此 $\chi(t)=t^2-mt+(m-1)$。于是 $R=\chi(-1)=2m$，$B=\chi(1)=0$。直接看，任取某室的一点，从中心朝该点延长射线（不取中心本身），它始终保持对每条过中心直线的符号，因此一直留在原室。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

旧排列的共同方向是竖直方向，投影到 $x$ 轴后是 $m$ 个点切出的 $m+1$ 个区间，其中 $m-1$ 个有界。加上 $y=0$ 后，矩形条带各被切成两个半柱，仍沿竖直某一方向无界；而共同方向已经为零，所以新排列没有相对有界室。总室数为 $2(m+1)$，等价地由 $(t-m)(t-1)$ 在 $-1$ 的值给出。增加水平线使法向量的秩从一升为二。删去它会降低秩，不能把秩一时剔掉的竖直方向与秩二时的全平面混在 (33.6) 中。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

除去共同的 $z$ 方向后，是平面中两个横坐标点和两个纵坐标点形成的方格排列。它的特征多项式为 $(t-2)^2$，故三维原排列的多项式是 $t(t-2)^2$，多出的 $t$ 正是那条共同方向。从公式得总室数 $(-1)^3\chi(-1)=9$，相对有界室数 $(-1)^2\chi(1)=1$。九个三维室都沿 $z$ 方向延伸，因此真正有界的室数为零；唯一相对有界室是单位方格上方的整条柱体。

</div>

[返回第三十三章习题](33_affine_arrangement_bounded_regions_and_recession_cones.md#习题)

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1 解。** $(6,4)=2(3,2)$，因 $\gcd(3,2)=1$，原始向量为 $(3,2)$、格点指数为 $2$。独立子集只有空集和该单向量，故
$$
                 E(t)=1+2t.
$$
当 $t=1$ 时整条线段上的格点为 $(0,0),(3,2),(6,4)$，共有三个。没有其他格点，因为在线段所在直线上的所有格向量恰为 $(3,2)$ 的整数倍。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2 解。** 两个单元素的指数分别为二、三，两元独立集的生成矩阵为 $\operatorname{diag}(2,3)$，指数为六。所以 (34.6) 给
$$
             E(t)=1+(2+3)t+6t^2=1+5t+6t^2.
$$
线段和是矩形 $[0,2]\times[0,3]$。膨胀以后，第一坐标有 $2t+1$ 种整数选择，第二坐标有 $3t+1$ 种，两者独立。其格点数 $(2t+1)(3t+1)$ 展开恰为上式。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3 解。** 删除指定的 $e_1$ 后列表为 $(2e_1,e_2)$，其闭格点多项式为
$$
 E_{\mathrm{del}}(t)=(2t+1)(t+1)=1+3t+2t^2.
$$
沿 $e_1$ 原始方向投影，$2e_1$ 成为零向量，$e_2$ 成为商格中的原始单位向量，所以投影列表为 $(0,\bar e_2)$，其多项式为 $E_{\mathrm{proj}}(t)=1+t$。被删除的 $e_1$ 指数为一，因此递推给
$$
 E(t)=1+3t+2t^2+t(1+t)=1+4t+3t^2 .
$$
直接从原线段和为 $[0,3]\times[0,1]$ 得 $(3t+1)(t+1)$，与上述结果一致。投影产生的零向量未被错误地当作一个新增独立方向。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4 解。** 原多项式为 $E(t)=1+4t+5t^2$，所以 $t=3$ 时格点数为 $1+12+45=58$。删除 $(2,0)$ 后留下 $(0,1),(1,1)$，二者原始、行列式绝对值为一，故
$$
 E_{\mathrm{del}}(t)=1+2t+t^2 .
$$
沿 $(1,0)$ 投影，两个剩余向量都成为商格中的同一个原始向量，所以投影线段和总长度为二，$E_{\mathrm{proj}}(t)=1+2t$。被删除向量指数为二，代入 (34.3)：
$$
 E_{\mathrm{del}}(t)+2t E_{\mathrm{proj}}(t)
 =1+2t+t^2+2t+4t^2=1+4t+5t^2.
$$
在 $t=3$ 时，删除计数为十六，收缩附加项为 $6\cdot7=42$，总数仍为五十八。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5 解。** 三个单向量指数为 $2,1,3$，和为六。二元子集的指数为对应两个坐标方向的整数长度乘积，即 $2,6,3$，总和为十一。三元子集唯一，指数为 $2\cdot1\cdot3=6$。故
$$
           E(t)=1+6t+11t^2+6t^3.
$$
直接的整数长方体计数为 $(2t+1)(t+1)(3t+1)$，展开也得到上述式子。最高次系数为六，长方体连续体积为 $2\cdot1\cdot3=6$，而环境格 $\mathbb Z^3$ 的基本胞体积为一，所以归一体积也是六。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1 解。** 由习题34.1 知闭计数多项式为 $E(t)=1+2t$，秩为一。因此
$$
 L^\circ(t)=-E(-t)=2t-1,\qquad
 |\partial_{\mathrm{rel}}(tZ)\cap\Lambda|=(1+2t)-(2t-1)=2 .
$$
在 $t=1$ 时，三个线段格点中只有 $(3,2)$ 在相对内部，两个端点 $(0,0),(6,4)$ 属于相对边界。三者虽然都位于平面中的一条直线上，相对内部仍含一个格点，不能用全平面的空内部来替代这里的相对内部。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2 解。** 矩形秩为二，闭计数多项式为 $E(t)=1+5t+6t^2$，故由互反
$$
 L^\circ(t)=E(-t)=1-5t+6t^2,\qquad
 |\partial(tZ)\cap\Lambda|=10t.
$$
对矩形 $[0,2t]\times[0,3t]$ 直接数内部，第一坐标可取 $1,\ldots,2t-1$，第二坐标可取 $1,\ldots,3t-1$。因此内部数为 $(2t-1)(3t-1)=6t^2-5t+1$，与互反精确一致。闭计数与内部计数之差即为十倍的整数膨胀尺度。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3 解。** 删除后只有水平线段 $(2e_1)$，秩为一；新向量 $e_2$ 不在水平实张成空间内，所以加入后秩为二，确实提升了维数。沿 $e_2$ 的投影限制到旧水平线段为单射，商格中的投影是长度二的格点线段。因此旧线段与投影线段的内部计数均为 $2t-1$。新向量的原始指数为一，由 (35.4)，
$$
 L^\circ(t)= t(2t-1)-(2t-1)
             =(2t-1)(t-1)=2t^2-3t+1.
$$
新矩形是 $[0,2]\times[0,1]$ 的整数膨胀，其内部直接计数也为 $(2t-1)(t-1)$。特别在 $t=1$ 时没有相对内部格点。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4 解。** 原来的两向量已有秩二，新加入的 $e_1$ 位于其张成空间内，秩不变。原单位正方形的内部计数为 $(t-1)^2$；沿 $e_1$ 投影的商格线段长度一，内部计数为 $t-1$。由 (35.3) 且 $m_{e_1}=1$，新内部数为
$$
 (t-1)^2+t(t-1)=(t-1)(2t-1).
$$
新图形为 $[0,2]\times[0,1]$，从严格开坐标区间直接得到的内部格点数恰为 $(2t-1)(t-1)$。虽然这一结果和上一题相同，但两题的删除后维数不同，所以中间递推的符号也不同。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5 解。** 例34.5 的多项式为 $E(t)=1+4t+5t^2$，秩为二。因此在 $t=3$ 时，
$$
       E(3)=58,\qquad L^\circ(3)=E(-3)=1-12+45=34,
$$
边界数为 $58-34=24$。由 (35.7)，秩 $r=2$ 为偶数，只有大小为奇数的独立子集对应的系数不会相消；这里独立子集最多含两个向量，故仅大小一的项贡献，其指数和为四。边界数的多项式是 $2\cdot4t=8t$，代入三恰为二十四。这解释了为什么二次体积项在边界数中抵消。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

对 $12$ 的头可选 $1,2$，对 $23$ 的头可选 $2,3$。四种端点相加得到 $(1,1,0),(1,0,1),(0,2,0),(0,1,1)$。因路径没有无向圈，任何定向也不含有向圈；由定理 36.2，四个不同的入度向量都是顶点。直接看，两条边差线性独立，所给线段和也确是一个以这四点为顶点的平行四边形。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

三角图的无环定向由三个点的严格次序给出，其入度是 $(0,1,2)$ 的六个排列，均为顶点。其他定向只有顺、逆两种绕圈方向，两者都给 $(1,1,1)$，相差反转整个有向三边圈。该点的单点割入度均为一、两点割入度均为二而内部边只有一条，故所有非平凡切割下界都严格，确为相对内部。由定理 36.1 已枚举全部定向入度，故再没有其他格点。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

取 $S=\{1,2,3\}$。其中有三条内部边，而 $x(S)=0+0+2=2<3$，直接违反 (36.2)。在匹配图中，只看左侧这三条内部边，它们的可用槽都在 $1,2,3$，那里总共两个槽，因而 Hall 条件失败。桥接到另一个三角形的槽不能帮这三条边，因为两端都在 $S$ 内。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

无环定向允许一个使箭头从前往后的顶点全序，而完全图中任两个点都有边连接，所以这个全序的两两相对位置全由定向确定。第 $i$ 个点恰从前面 $i-1$ 个点得到入边，因而入度向量是 $(0,1,\ldots,n-1)$ 的排列。反过来任一排列指定这样的顺序，定向从前到后便得到它。由定理 36.2，这些恰是全部顶点；一个有限线段和多面体是其顶点的凸包，结论成立。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

令 $k=0,1,2$ 表示两条 $ab$ 边中指向 $a$ 的条数，令 $\ell=0,1$ 表示 $bc$ 是否指向 $c$。相应向量恰为
$$
(x_a,x_b,x_c)=(k,3-k-\ell,\ell),
$$
因此有六个不同向量。对每个向量，$bc$ 的方向固定，$ab$ 的选择数为 $\binom2k$，即随 $k$ 为 $1,2,1$。无论 $bc$ 指向哪里，在 $\{c\}$ 与 $\{a,b\}$ 中总有一侧没有任何跨割入边，因此某条割下界取等。按推论 36.3，它们均不在相对内部。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

三角形的森林可有零、一、二条边；三条一起构成圈。按 (37.1)，
$$
L(t)=1+(a+b+c)t+(ab+bc+ca)t^2,\qquad
L^\circ(t)=1-(a+b+c)t+(ab+bc+ca)t^2 .
$$
符号因秩为二而为 $L(-t)$。取无权且 $t=1$，闭格点数为 $7$、内部数为 $1$，正合六个无环入度向量与一个两向有向圈的公共入度向量。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

桥可任意选而不成圈，圈边仅排除取足全部的选择。因此闭多项式为 $(1+t)^h((1+t)^m-t^m)$。顶点数为 $m+h$，所以秩为 $m+h-1$；将 $t$ 换为 $-t$ 后乘该秩的符号，得
$$
L^\circ(t)=(t-1)^h\bigl(t^m-(t-1)^m\bigr).
$$
若 $h=0$，$t=1$ 有一内部点。若 $h>0$，$t=1$ 无内部点，而 $t=2$ 时为 $2^m-1>0$，第一次在二次膨胀。桥的条数只表现为 $(t-1)^h$，并不把最小正膨胀次数推到二以上。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

$K_4$ 有六边，零、一、二条边的森林数为 $1,6,15$；三条边子集共 $\binom63=20$，其中四个三角形不是森林，剩下 $16$ 个均为生成树。故
$$
L(t)=1+6t+15t^2+16t^3,\qquad
L^\circ(t)=-1+6t-15t^2+16t^3 .
$$
代入 $t=1$ 得内部数六。直接看严格割，单点要求入度正，补割要求每个点也有出边，故入度在 $\{1,2\}$ 内。总和为六，恰有两点入度二、两点入度一。这样的六个排列对两点割有 $x(S)\ge2>1=|E(S)|$，对三点割则有 $x(S)=6-x(V\setminus S)\ge4>3=|E(S)|$，故每个都确在相对内部。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

两个三角形各自沿圈一致定向。如果连接边容量二，在第一次膨胀把它的两份副本取相反方向，两圈可以彼此到达，故所得定向强连通，给一个内部格点。若容量一，则跨割只能朝一个方向，至少有一个三角形无法沿有向路进入另一个，不可能得到内部格点。即使两个三角形间的连接边容量二，另加一条容量一的叶边也会产生一个单边割，因此第一次不再有内部格点；二次膨胀时叶边已有两份，每条边可用相反的两方向，强连通恢复，最小次数变为二。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

设 $n$ 为顶点数，根基的 Gram 矩阵是 $I_{n-1}+\mathbf1\mathbf1^{\mathsf T}$：向量 $\mathbf1$ 方向的特征值为 $n$，其正交补特征值为 $1$。行列式为 $n$，故基本平行体积为 $\sqrt n$。三角形的三棵生成树由每两条边取得，容量积的和为 $2\cdot3+2\cdot4+3\cdot4=26$，这既是 $L(t)$ 的二次系数也是格面积。其在三坐标和固定的平面内的欧氏面积为 $26\sqrt3$，因为在二维的根格里单位格平行四边形本来就有欧氏面积 $\sqrt3$，并非面积计算多数了一份森林。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** $K-x=[a-x,b-x]$，极区间是 $[-1/(x-a),1/(b-x)]$，故 $V(x)=(x-a)^{-1}+(b-x)^{-1}$。导数为 $-(x-a)^{-2}+(b-x)^{-2}$，在内点等于零恰在 $x=(a+b)/2$。极区间在该点对称，也直接核对其重心为零。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 单位球的 Santaló 点为零，仿射协变性给 $s(K)=c$。因 $(B_1)^\circ=B_1$，在该点取极得到 $A^{-\mathsf T}B_1=\{y:\|A^{\mathsf T}y\|\le1\}$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 单位球在零点的支撑函数恒为一。式 (38.2) 的积分矩阵由旋转不变性是标量矩阵；也可逐项以坐标反射使非对角项相消，再以坐标置换使各对角项相等。迹为 $(d+1)\sigma(S^{d-1})$，故 $D^2V(0)=(d+1)\kappa_d I$，各方向同系数。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 平移后原体为 $[-(2-\delta),\delta]\times[-1,1]$。若极坐标写 $(p,q)$，则在 $p\ge0$ 时不等式为 $\delta p+|q|\le1$，在 $p\le0$ 时为 $-(2-\delta)p+|q|\le1$。四顶点是 $(1/\delta,0),(-1/(2-\delta),0),(0,1),(0,-1)$；利用两块共底三角形，面积为 $\delta^{-1}+(2-\delta)^{-1}\sim\delta^{-1}$，与一般爆发下界同阶。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 对群中任意变换 $T$，因 $T(K)=K$，协变性给 $T(s(K))=s(T(K))=s(K)$。所以 $s(K)$ 是公共固定点，按唯一性就是 $p$。等边三角形在绕顶点重心旋转 $120^\circ$ 所生成的群下不变，却不是中心对称；该重心是群唯一公共固定点，也是其 Santaló 点。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 标准三角形的重心坐标为 $(1/3,1/3,1/3)$，故最小极体面积为 $1/(2(1/3)^3)=27/2$。标准三角形原面积为 $1/2$，面积积为 $27/4$。任意非退化三角形都是标准三角形的可逆仿射像，故其面积积相同。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 重心坐标为 $(1/4,1/2,1/4)$，极顶点是 $(4,4),(-2,0),(0,-4)$。面积为 $1/(2\cdot(1/4)(1/2)(1/4))=16$；乘原面积 $1/2$ 得八，比在重心取得的 $27/4$ 大。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 四面体的体积积是 $4^4/(3!)^2=64/9$，平行六面体的体积积是 $4^3/3!=32/3$，椭球的体积积是 $(4\pi/3)^2=16\pi^2/9$。第一个比第二个小；第二个比第三个小等价于 $6<\pi^2$，后者成立。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 顶点重心为 $(4/3,2)$，正是 Santaló 点。从 $(1,1)$ 出发两条边向量为 $(3,1),(-2,2)$，行列式为 $8$，故原面积为四。标准三角形的最小极体面积 $27/2$ 再乘仿射变换的逆行列式倍数 $1/8$，得 $27/16$；面积积为 $27/4$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 单个坐标趋零时，$b_0\cdots b_d=\varepsilon((1-\varepsilon)/d)^d$，故极体积 $\sim d^d/(d!\,\varepsilon)$。两个坐标同时为 $\varepsilon$ 时，乘积为 $\varepsilon^2((1-2\varepsilon)/(d-1))^{d-1}$，故极体积 $\sim(d-1)^{d-1}/(d!\,\varepsilon^2)$。向两个面同时靠近，极体积从一阶负幂变成二阶负幂发散。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

先选 $x_1$ 有 $q$ 种，再选 $x_2$ 有 $q-1$ 种，依次到 $q-n+1$ 种，所以 $\chi(t)=t(t-1)\cdots(t-n+1)$。实补空间的室由严格排序给出，共 $n!$ 个；在对角方向商中每个室仍是由正齐次不等式给出的锥，非零点可沿射线走向无穷远，因此没有相对有界室。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

$kn=3$，故 $\chi(t)=t(t-4)(t-5)$。总室数 $5\cdot6=30$，相对有界室数 $3\cdot4=12$。六个严格排序区被标签置换传递作用，每区恰有 $30/6=5$ 个室。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

商直线在 $-k,-k+1,\ldots,k$ 的 $2k+1$ 个整数位置切开，得到 $2k+2$ 个区间。只有两端无界，所以相对有界室为 $2k$ 个。乘积公式在 $n=2$ 仅有 $j=1$ 一项，恰给这两数。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

对任意补集点 $(x_1,\ldots,x_n)$，所有同时平移的点仍在补集中；要求第一坐标为零固定了唯一的平移量 $-x_1$。每个平移轨道恰有 $q$ 个点（第一坐标取不同值），所以截面点数为总数除以 $q$。结合无限多个好素数的取值，截面特征多项式为 $\prod_{j=1}^{n-1}(t-kn-j)$。这个除法消去的是共同方向，不是对标签重新排顺序。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

$kn=8$，总室为 $10\cdot11\cdot12=1320$，相对有界室为 $8\cdot9\cdot10=720$。置换坐标保持排列与有界性，四阶排序区共 $24$ 个，所以每区分别有 $55$ 个室和 $30$ 个相对有界室。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

允许的方程常数为 $-1,0,1,2$，在商直线上是四个切点，因此总五室，其中内侧三个有界。公式也给 $kn=4$，两种室数分别是 $4+1=5$ 和 $4-1=3$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

顺序 $1,2,3,1$ 只有回到一时下降，最低间隙总长 $3+1=4$，余量七，得三元非负整数组数 $\binom92=36$。顺序 $1,3,2,1$ 有两处下降，最低总长五，余量六，得 $\binom82=28$。标签一起点有十一种，总补集数 $11(36+28)=704$，也等于 $11(11-3)^2$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

扩展 Catalan 给 $t(t-4)(t-5)$，总室三十，相对有界十二。Shi 给 $t(t-3)^2$，总室十六，相对有界四。两种排列都在三维环境中，其秩都是二，故两个代值使用相同的符号约定。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

剩余三个标签的排列中，上升顺序下降零次有一个，完全反向下降两次也只有一个，另四个下降一次。记 $N=q-4$，则补集点数为
$q[\binom{N+2}3+4\binom{N+1}3+\binom N3]$。括号是 Worpitzky 求和，也能提取公因子 $N/6$ 后直接化简为 $N^3$，所以点数是 $q(q-4)^3$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

若从 $2$ 顺时针到 $3$ 的短弧长二，则 $x_2-x_3=-2$（模足够大的 $q$），不在禁止区间 $\{-1,0,1,2\}$。若从 $3$ 到 $2$ 的短弧长二，则同一对标签的差 $x_2-x_3=2$，已被禁止。Catalan 两方向都禁长二，统一要求至少三步；在 Shi 里对上升的标签套用该阈值会无端漏算合格占位。

</div>

## 第四十二章

[返回第四十二章](42_minkowski_volume_polynomial_and_mixed_volumes.md)

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 和集是盒子 $\prod_{j=1}^d[0,t_j]$ 在线性映射 $(s_1,\ldots,s_d)\mapsto\sum_j s_jv_j$ 下的像。若 $v_j$ 线性无关，体积按雅可比的绝对值缩放，得到 $|\det(v_1,\ldots,v_d)|\,t_1\cdots t_d$。若它们线性相关，和集落在真线性子空间内，体积与行列式都是零。即使某个 $t_j=0$，公式也给出零体积。除以 $d!$ 可得 $V(K_1,\ldots,K_d)=|\det(v_1,\ldots,v_d)|/d!$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 体积为 $(s+at)(s+bt)(s+ct)$。其中 $s^2t$ 系数是 $a+b+c$，$st^2$ 系数是 $ab+bc+ca$。于是 $V(C,C,R)=(a+b+c)/3$，$V(C,R,R)=(ab+bc+ca)/3$。选 $a=2,b=1,c=1/2$，则 $abc=1$，因此两盒体积相同，而 $V(C,C,R)=7/6$，大于 $V(C,C,C)=1$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 对固定的 $y=(x_2,\ldots,x_d)$，切片非空当且仅当 $y_i\ge0$ 且 $\sum_i y_i\le s$。原切片的纵向长度为 $s-\sum_i y_i$。加上 $tI$ 后，投影区域不变，每条非空切片增加长度 $t$。这片 $(d-1)$ 维单纯形的体积为 $s^{d-1}/(d-1)!$，而原单纯形体积为 $s^d/d!$。积分给出

$$
\operatorname{vol}_d(s\Delta+tI)=\frac{s^d}{d!}+\frac{ts^{d-1}}{(d-1)!}.
$$

由 (42.4)，$ts^{d-1}$ 的系数等于 $d\,V(\Delta[d-1],I)$，所以所求混合体积为 $1/d!$。当 $s=0$，和集只是一条线段，在 $d\ge2$ 时体积为零，公式也给零。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 到立方体的最近点逐坐标由截到 $[0,1]$ 得到。最近点落在某个面的内部时，外层沿法向是一段长 $t$ 的直柱，所以六面共贡献 $6t$。落在棱的内部时，横截面是半径 $t$ 的四分之一圆盘，一根棱长为一，十二根贡献 $12\pi t^2/4=3\pi t^2$。落在顶点时，各点的外层是球的八分之一，八个顶点贡献完整球体积 $4\pi t^3/3$。合上原立方体的体积一，得

$$
\operatorname{vol}_3(C+tB_3)=1+6t+3\pi t^2+\frac{4\pi}{3}t^3.
$$

一次、二次系数分别为 $3V(C,C,B_3)$ 与 $3V(C,B_3,B_3)$，所以这两个混合体积依次为 $2,\pi$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 将体积三元多项式记作 $p(s,t,u)$。把三个变量分别取 $0$ 或 $1$，以三次有限差分取值。任何缺一个变量的单项会因该变量为 $0,1$ 的两份贡献相消。齐次三次项中唯一同时含三个变量的是 $stu$，于是

$$
\begin{aligned}
6V(K,L,M)={}&\operatorname{vol}_3(K+L+M)
-\operatorname{vol}_3(K+L)-\operatorname{vol}_3(K+M)-\operatorname{vol}_3(L+M)\\
&+\operatorname{vol}_3(K)+\operatorname{vol}_3(L)+\operatorname{vol}_3(M).
\end{aligned}
$$

$p(0,0,0)$ 为零。若 $M=\{m\}$，在和中加入它只作平移，含 $M$ 和去掉 $M$ 的对应体积相等，它自己的三维体积为零。所有项抵消，所以混合体积为零。

</div>
