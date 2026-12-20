# 第九章　近端映射与牢固非扩张性

一次测量给出一个读数 $x$。如果把读数一律改成零，小波动是没有了，大信号也会丢掉；如果原样保留，又没有起到任何修正作用。不妨让新读数 $u$ 为两件事付费：保留的幅度花费 $|u|$，改动读数花费 $\tfrac12(u-x)^2$。当 $x=\tfrac12$ 时，沿 $|u|$ 在原读数处的斜率做一步下降，步长取 $1$，就会走到 $-\tfrac12$。但这个结果的总花费是 $1$，比直接取 $u=0$ 的 $\tfrac18$ 还大。

与其先看斜率、再决定走多远，不如直接把两项加起来比较。这样做，小读数可以恰好归零，大读数却只向零挪一段。把绝对值换成别的凸代价，甚至把不允许的选择标成无穷大的代价，这种更新还一定有唯一的结果吗？如果输入只变动了一点，输出又会变动多少？

## 9.1 平方距离怎样保证有解

本章的输入和输出都在有限维实欧氏空间 $E$ 中。内积记为 $\langle\cdot,\cdot\rangle$，相应的范数记为 $\|\cdot\|$。允许代价取 $+\infty$，就能在同一个式子里表示惩罚与约束。

**定义 9.1（函数类与记号）。** 对函数 $f:E\to\mathbb R\cup\{+\infty\}$，记有效域为 $\operatorname{dom}f=\{u\in E:f(u)<+\infty\}$。若有效域非空，则称 $f$ **正常**。若每当 $u_k\to u$ 都有 $f(u)\le \liminf_{k\to\infty}f(u_k)$，则称 $f$ **下半连续**。凸性要求对每对 $u,v\in\operatorname{dom}f$ 和每个 $t\in[0,1]$ 都有
$$
f((1-t)u+tv)\le (1-t)f(u)+tf(v).
$$
函数的**上图**记为 $\operatorname{epi}f=\{(u,r)\in E\times\mathbb R:f(u)\le r\}$。

平方距离在远处很大，但这还不够：要保证两项之和也会增长，必须控制 $f$ 下降的速度。一个全局仿射下界就够用，而且这条下界不必在任何点与 $f$ 相切。

**引理 9.2（全局仿射下界）。** 设 $E$ 为有限维欧氏空间，$f:E\to\mathbb R\cup\{+\infty\}$ 正常、下半连续且凸。则存在 $a\in E$ 和 $b\in\mathbb R$，使每个 $u\in E$ 都满足 $f(u)\ge\langle a,u\rangle+b$。

**证明。** 令 $C=\operatorname{epi}f$。正常性保证 $C$ 非空，凸性保证 $C$ 中两点的凸组合仍在 $C$ 中。若 $(u_k,r_k)\in C$ 趋于 $(u,r)$，则 $f(u)\le\liminf_k f(u_k)\le r$，故 $C$ 闭。

取 $u_0\in\operatorname{dom}f$，令 $z_0=(u_0,f(u_0)-1)$。这个点在 $C$ 外。《凸几何与离散几何》第二章命题 2.2、2.4 中的最近点结果指出：在有限维欧氏空间中，任意点到非空闭凸集都有唯一最近点。将它用于积欧氏空间 $E\times\mathbb R$ 中的 $z_0$ 和 $C$，记所得最近点为 $p$。

对任意 $w\in C$ 和 $0<t\le1$，点 $p+t(w-p)$ 属于 $C$。比较它和 $p$ 到 $z_0$ 的平方距离，得到
$$
0\le -2t\langle z_0-p,w-p\rangle+t^2\|w-p\|^2.
$$
除以 $t$ 再令 $t\downarrow0$。写 $n=z_0-p=(v,s)$，$h=\langle n,p\rangle$，便有
$$
\langle n,w\rangle\le h<\langle n,z_0\rangle\qquad(w\in C).
$$
第二个不等式是严格的，因为 $\langle n,z_0\rangle-h=\|z_0-p\|^2>0$。现在用与 $z_0$ 有相同第一坐标的上图点 $w_0=(u_0,f(u_0))$ 来检验分离式：
$$
s=\langle n,w_0-z_0\rangle\le h-\langle n,z_0\rangle<0.
$$
正是这个严格的符号让我们能把分离式解成高度的下界。对任意 $u\in\operatorname{dom}f$，将 $w=(u,f(u))$ 代入，得 $f(u)\ge(\langle v,u\rangle-h)/(-s)$。域外函数值为 $+\infty$，同一不等式也成立。

**命题 9.3（加入平方距离后的存在与唯一性）。** 设 $E$ 为有限维欧氏空间，$f:E\to\mathbb R\cup\{+\infty\}$ 正常、下半连续且凸。对任意 $x\in E$ 和 $\lambda>0$，函数
$$
F_x(u)=f(u)+\frac{1}{2\lambda}\|u-x\|^2,\qquad u\in E,
$$
取得有限的最小值，且取得该值的点唯一。

**证明。** 用引理 9.2 的仿射下界配方，得到
$$
F_x(u)\ge
\frac{1}{2\lambda}\|u-(x-\lambda a)\|^2
+\langle a,x\rangle+b-\frac{\lambda}{2}\|a\|^2.
$$
右侧有有限下界，且当 $\|u\|\to\infty$ 时趋于 $+\infty$。另一方面，$F_x$ 至少在有效域内有一个有限值。因此 $m=\inf_{u\in E}F_x(u)$ 是实数。取有效域内的序列使其函数值趋于 $m$。由上式，该序列有界，故在有限维空间中有收敛子列。$F_x$ 是下半连续函数与连续函数之和，仍下半连续，所以子列极限处的值不大于 $m$，从而等于 $m$。

若 $p,q$ 都取得最小值，由 $f$ 的凸性及平方范数的中点展开，
$$
F_x\!\left(\frac{p+q}{2}\right)
\le \frac{F_x(p)+F_x(q)}{2}-\frac{\|p-q\|^2}{8\lambda}
= m-\frac{\|p-q\|^2}{8\lambda}.
$$
若 $p\ne q$，右侧就小于 $m$，这与 $m$ 是下确界矛盾。

**定义 9.4（近端映射）。** 对有限维欧氏空间 $E$ 上的正常下半连续凸函数 $f$，固定 $\lambda>0$。定义 $\operatorname{prox}_{\lambda f}:E\to E$，让 $\operatorname{prox}_{\lambda f}(x)$ 等于命题 9.3 中 $F_x$ 的唯一极小点。输入 $x$ 可以在有效域外；函数值为 $+\infty$ 禁止的是某些候选输出，而不是某些输入。

**反例 9.5（缺少下半连续性，最小值可能取不到）。** 在 $\mathbb R$ 上令 $f(u)=0$ 当 $u>0$，令 $f(u)=+\infty$ 当 $u\le0$。它正常且凸，但 $1/k\to0$ 时函数值始终为零，故它在零处不下半连续。取 $x=0$，任意 $\lambda>0$ 对应的目标在 $u>0$ 时为 $u^2/(2\lambda)$，其余点为 $+\infty$。下确界是零，却没有点取到它。平方项能控制远处的函数值，不能补上缺失的边界点。

## 9.2 在输出处找次梯度

近端问题不是在输入处求一个斜率，再据此走一步。它要求我们找到一个输出，使代价的次梯度与平方距离的梯度在那里恰好抵消。

**定义 9.6（凸次梯度，重述）。** 前文“凸次梯度与最优性”中的定义如下。设 $f:E\to\mathbb R\cup\{+\infty\}$ 为有限维欧氏空间上的凸函数。对 $p\in\operatorname{dom}f$，令
$$
\partial f(p)=
\{v\in E:f(u)\ge f(p)+\langle v,u-p\rangle\ \text{对每个 }u\in E\}.
$$
集合中的向量称为 $f$ 在 $p$ 处的次梯度。对 $p\notin\operatorname{dom}f$，规定 $\partial f(p)=\varnothing$。

**命题 9.7（次梯度刻画）。** 设 $E$ 为有限维欧氏空间，$f:E\to\mathbb R\cup\{+\infty\}$ 正常、下半连续且凸。对任意 $\lambda>0$ 及 $x,p\in E$，
$$
p=\operatorname{prox}_{\lambda f}(x)
\quad\Longleftrightarrow\quad
\frac{x-p}{\lambda}\in\partial f(p).
$$
若这两个等价条件成立，则命题 9.3 中的目标还满足
$$
F_x(u)\ge F_x(p)+\frac{1}{2\lambda}\|u-p\|^2
\qquad(u\in E).
$$

**证明。** 若 $p$ 在有效域外，按命题 9.3 和定义 9.6，等价式两边都不成立。以下设 $p$ 在有效域内。

若 $p$ 是极小点，任取 $u\in\operatorname{dom}f$，沿从 $p$ 到 $u$ 的线段取 $u_t=p+t(u-p)$，其中 $0<t\le1$。由 $f$ 的凸性及平方项的展开，
$$
\begin{aligned}
0&\le F_x(u_t)-F_x(p)\\
&\le t\left(f(u)-f(p)+\frac{\langle p-x,u-p\rangle}{\lambda}\right)
+\frac{t^2}{2\lambda}\|u-p\|^2.
\end{aligned}
$$
除以 $t$ 再令 $t\downarrow0$，二阶余项便消失，得到 $f(u)\ge f(p)+\langle(x-p)/\lambda,u-p\rangle$。对域外的 $u$，此式也成立。这正是定义 9.6 所要求的不等式。

反之，若 $(x-p)/\lambda\in\partial f(p)$，则对每个 $u\in\operatorname{dom}f$，次梯度下界恰好抵消平方项展开后的线性项：
$$
\begin{aligned}
F_x(u)-F_x(p)
&\ge \frac{\langle x-p,u-p\rangle}{\lambda}
+\frac{\langle p-x,u-p\rangle}{\lambda}
+\frac{\|u-p\|^2}{2\lambda}\\
&=\frac{\|u-p\|^2}{2\lambda}.
\end{aligned}
$$
域外 $F_x(u)=+\infty$，故所述二次增长不等式对所有 $u$ 成立。由此 $p$ 是唯一极小点。

特别地，取 $p=x$，命题 9.7 就把“不改动输入”化成了 $0\in\partial f(x)$。按照定义 9.6，这恰好意味着 $x$ 已经是 $f$ 的一个全局极小点。

## 9.3 软阈值与投影

**例题 9.8（绝对值的软阈值）。** 对 $f(u)=|u|$，求任意 $x\in\mathbb R$ 和 $\lambda>0$ 对应的 $\operatorname{prox}_{\lambda f}(x)$。

**解。** 绝对值是有限连续凸函数。若 $p>0$，在定义 9.6 的不等式中取 $u=p\pm\varepsilon$，其中 $0<\varepsilon<p$，便得到次梯度只能是 $1$；而 $|u|\ge u$ 保证 $1$ 的确是次梯度。若 $p<0$，用 $0<\varepsilon<|p|$ 作同样的两侧检验，得到次梯度只能是 $-1$，它由 $|u|\ge -u$ 验证。若 $p=0$，取 $u=1$ 和 $u=-1$ 得到 $-1\le v\le1$，且这个范围内的每个 $v$ 都满足 $vu\le |u|$。

于是按命题 9.7，正的输出必须满足 $p=x-\lambda>0$，负的输出必须满足 $p=x+\lambda<0$，零输出则恰好要求 $x/\lambda\in[-1,1]$。因此
$$
\operatorname{prox}_{\lambda f}(x)=
\begin{cases}
x+\lambda,&x<-\lambda,\\
0,&-\lambda\le x\le\lambda,\\
x-\lambda,&x>\lambda.
\end{cases}
$$
这叫**软阈值**：阈值内连同端点一起归零，阈值外则向零挪动 $\lambda$，并非原样保留。开头的代价对应 $\lambda=1$，所以 $\tfrac12$ 变为零，$3$ 变为 $2$。

**例题 9.9（把集合约束写成代价）。** 设 $C$ 是有限维欧氏空间 $E$ 中的非空闭凸集。它的扩展值指示函数 $\iota_C$ 在 $C$ 上取 $0$，在 $C$ 外取 $+\infty$。求任意 $x\in E$ 和 $\lambda>0$ 对应的 $\operatorname{prox}_{\lambda\iota_C}(x)$。

**解。** 有效域是非空凸集 $C$，而函数在域上常为零，所以它正常且凸。凡是趋向域外一点的序列，因 $C$ 闭，最终都在域外；在域内，函数值零又是全局下界。这就验证了下半连续性。近端问题只能在 $C$ 内选点，在那里目标就是乘以正常数的平方距离。因此
$$
\operatorname{prox}_{\lambda\iota_C}(x)=P_C(x),
$$
其中 $P_C(x)$ 是 $x$ 到 $C$ 的欧氏投影，结果与 $\lambda$ 无关。

这个例子也说明了次梯度刻画怎样包含集合约束。对 $p\in C$，将 $\iota_C$ 代入定义 9.6，再用命题 9.7，得到 $p=P_C(x)$ 恰好等价于
$$
\langle x-p,u-p\rangle\le0\qquad(u\in C).
$$
这里不必给集合边界求导。例如 $C=[0,+\infty)$ 时，$x\ge0$ 可取 $p=x$；$x<0$ 可取 $p=0$，因为 $xu\le0$ 对每个 $u\ge0$ 成立。因此输出是 $\max\{x,0\}$。与反例 9.5 不同，这次零可以被选到。

## 9.4 两个近端点能相距多远

软阈值会把一段输入都送到零，但在阈值之外，两个输入的差又可能原样保留。要理解近端更新如何处理输入的变化，不能只看输出差的长度，还要看它与输入差的方向关系。

**定义 9.10（非扩张与牢固非扩张）。** 设 $T:E\to E$，其中 $E$ 是有限维欧氏空间。若对任意 $x,y\in E$ 都有 $\|T(x)-T(y)\|\le\|x-y\|$，称 $T$ **非扩张**。若对任意 $x,y\in E$ 都有
$$
\|T(x)-T(y)\|^2\le\langle T(x)-T(y),x-y\rangle,
$$
称 $T$ **牢固非扩张**。

**命题 9.11（近端映射的牢固非扩张性）。** 设 $E$ 为有限维欧氏空间，$f:E\to\mathbb R\cup\{+\infty\}$ 正常、下半连续且凸。对每个 $\lambda>0$，映射 $T=\operatorname{prox}_{\lambda f}$ 牢固非扩张。令 $R(x)=x-T(x)$，则对任意 $x,y\in E$，
$$
\|T(x)-T(y)\|^2+\|R(x)-R(y)\|^2\le\|x-y\|^2.
$$
特别地，$T$ 和 $R$ 都非扩张。

**证明。** 先看次梯度的单调性。任取 $p,q\in\operatorname{dom}f$、$a\in\partial f(p)$ 和 $b\in\partial f(q)$。按定义 9.6，在 $p$ 处用 $q$ 作比较，在 $q$ 处用 $p$ 作比较，得到
$$
f(q)\ge f(p)+\langle a,q-p\rangle,\qquad
f(p)\ge f(q)+\langle b,p-q\rangle.
$$
相加即得 $\langle a-b,p-q\rangle\ge0$。现在令 $p=T(x)$、$q=T(y)$。按命题 9.7，可以取 $a=(x-p)/\lambda$、$b=(y-q)/\lambda$，从而
$$
0\le\lambda\langle a-b,p-q\rangle
=\langle x-y,p-q\rangle-\|p-q\|^2.
$$
这就是牢固非扩张不等式。再记 $d=p-q$、$r=R(x)-R(y)$，则 $x-y=d+r$，上式给出 $\langle d,r\rangle\ge0$。展开 $\|d+r\|^2$ 得到所述的两个平方之和的估计；去掉其中任一非负项，就得到另一个映射的非扩张性。

换句话说，输入的差分成了输出的差和残差的差，这两部分的内积非负，不会彼此抵消。牢固非扩张也不要求距离总是严格缩短：在例题 9.8 中，若两个输入都大于 $\lambda$，输出只是同减 $\lambda$，距离不变。

**反例 9.12（非扩张不一定牢固）。** 映射 $T:\mathbb R\to\mathbb R$，$T(x)=-x$，保持所有距离，因而非扩张。但取 $x=1$、$y=0$，定义 9.10 中牢固非扩张不等式的左边是 $1$，右边是 $-1$。因此仅仅不增距，并不足以让一个映射成为命题 9.11 所述的近端映射。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1（带线性项的二次代价）。** 设 $E=\mathbb R^d$，$d\ge1$，$a,b\in E$，$\alpha\ge0$。令 $f(u)=\frac{\alpha}{2}\|u-a\|^2+\langle b,u\rangle$。对任意 $\lambda>0$，求近端映射 $T=\operatorname{prox}_{\lambda f}$，并求使 $\|T(x)-T(y)\|\le L\|x-y\|$ 对所有 $x,y\in E$ 成立的最小 $L\ge0$。说明 $\alpha=0$ 时映射的形式。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2（给软阈值加上区间约束）。** 设 $C=[a,b]\subset\mathbb R$，$a\le b$，令 $f(u)=|u|+\iota_C(u)$。记 $S_\lambda$ 为例题 9.8 中的软阈值映射。证明对任意 $x\in\mathbb R$ 和 $\lambda>0$，有 $\operatorname{prox}_{\lambda f}(x)=P_C(S_\lambda(x))$。再给一组参数，使得交换两步的次序会改变结果。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3（没有凸性时怎样选极小点）。** 在 $\mathbb R$ 上令 $f=\iota_{\{-1,1\}}$，指示函数仍按例题 9.9 的方式取值。验证它正常、下半连续但不凸。固定任意 $\lambda>0$，求每个 $x\in\mathbb R$ 对应的 $f(u)+(u-x)^2/(2\lambda)$ 的极小点集合。能否从每个集合中选一个点，得到定义在整个 $\mathbb R$ 上的非扩张映射？

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4（牢固非扩张的代数判据）。** 设 $T:E\to E$ 是有限维欧氏空间上的映射，$I$ 为恒等映射。证明 $T$ 牢固非扩张当且仅当 $2T-I$ 非扩张。由此推出：若 $T$ 牢固非扩张，则 $I-T$ 也牢固非扩张。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5（强凸时的距离估计）。** 设 $E$ 为有限维欧氏空间，$f:E\to\mathbb R\cup\{+\infty\}$ 正常、下半连续且凸，并且对某个 $\mu>0$，函数 $u\mapsto f(u)-\frac{\mu}{2}\|u\|^2$ 凸。固定任意 $\lambda>0$，记 $P=\operatorname{prox}_{\lambda f}$。证明对任意 $x,y\in E$，
$$
(1+\lambda\mu)\|P(x)-P(y)\|^2
\le \langle P(x)-P(y),x-y\rangle.
$$
据此给出 $P$ 的 Lipschitz 常数上界，并举例说明这个上界不能统一减小。

</div>
