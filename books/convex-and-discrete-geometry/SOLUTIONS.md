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
