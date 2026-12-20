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
