# 第一百六十六章 一般周期输入下球形 Play 的弹性交集、塑性唯一性与逐圈吸引

上一章对平面圆周输入得到了精确周期响应及其吸引速度。本章不再要求输入是圆，只假设有限维球形屈服集和绝对连续周期输入。决定长期响应的关键是整个周期内是否存在一个能始终保持不变的 play 状态；这等价于一族移动球的交集是否非空。两种情形分别导致弹性记忆与唯一塑性周期吸引子。

## 166.1 周期映射及周期解存在

设 $H=\mathbb R^d$、$C=a\overline B$、$a>0$，输入 $r:[0,\infty)\to H$ 在每个有限区间绝对连续，周期为 $T>0$。令 $u=r-v$ 和 $v$ 满足上一章的 Play–Stop 包含式。每个初始 stop 值 $v_0\in C$ 给出唯一解，并由第163章同输入稳定性，

$$
\|v(t;v_0)-v(t;\widetilde v_0)\|\le\|v_0-\widetilde v_0\|.
$$

定义一圈映射 $\mathcal P:C\to C$ 为 $\mathcal P(v_0)=v(T;v_0)$。它非扩张、连续，将有限维紧凸球映入自身。Brouwer 不动点定理（这里使用有限维拓扑不动点定理作为输入）给至少一个固定点 $v_p^0$。由于输入周期性及解唯一性，从固定点出发的 stop 解 $v_p(t+T)=v_p(t)$；play 解 $u_p=r-v_p$ 也为周期。反之每个周期解的初始状态都是 $\mathcal P$ 的不动点。这一存在性本身还不保证唯一或所有初始值都收敛。

## 166.2 球形法锥的加强距离控制

对同一输入的两个解 $(u,v)$、$(\widetilde u,\widetilde v)$，记 $d(t)=\|v(t)-\widetilde v(t)\|$。若 $u'\ne0$，则 $\|v\|=a$ 且 $u'=(\|u'\|/a)v$。所以

$$
\langle v-\widetilde v,u'\rangle
=\frac{\|u'\|}{a}(a^2-\langle v,\widetilde v\rangle)
\ge\frac{\|u'\|}{2a}d(t)^2,
$$

因为 $\|\widetilde v\|\le a$。若 $u'=0$，不等式也成立。对另一解交换角色得
$\langle\widetilde v-v,\widetilde u'\rangle\ge\frac{\|\widetilde u'\|}{2a}d(t)^2$。相加并使用 $v'-\widetilde v'=-(u'-\widetilde u')$，得到几乎处处

$$
\frac{d}{dt}d(t)^2\le
-\frac{\|u'\|+\|\widetilde u'\|}{a}d(t)^2 .
$$

用指数积分因子及绝对连续性，

$$
\boxed{d(t)\le d(0)\exp\left[-\frac{\operatorname{Var}_{[0,t]}u+
\operatorname{Var}_{[0,t]}\widetilde u}{2a}\right].}
$$

该估计比一般凸集上的非扩张更强，因为它将距离收缩与实际塑性路径长度联系起来。这里不用依赖绝对连续距离在零处的可除性，直接处理其平方即可。

## 166.3 弹性交集为空：唯一周期解与指数级逐圈吸引

定义周期弹性交集

$$
D_*=\bigcap_{0\le t\le T}(r(t)-C)=
\{c\in H:\|r(t)-c\|\le a\ \text{对所有 }t\}.
$$

若 $c\in D_*$，则 $u(t)\equiv c$、$v(t)=r(t)-c$ 是合法弹性周期解（$u'=0$）。反之，任何 play 状态在一个周期内变差为零的周期解都有常数值 $c\in D_*$。

假设 $D_*=\varnothing$。第1节已给存在周期解 $(u_p,v_p)$，必有

$$
L_p=\operatorname{Var}_{[0,T]}u_p>0
$$

否则它将给出交集元素。比较任意初始解与该周期解，在第2节指数中仅保留后者的变差，令 $t=kT$ 得

$$
\|v(kT)-v_p(0)\|\le
e^{-kL_p/(2a)}\|v(0)-v_p(0)\|.
$$

因此 $\mathcal P$ 的不动点唯一：若另有固定点，将其代入左端，距离每圈不变，而右端指数消失，只能相等。由同输入非扩张，该距离控制还适用于整圈路径：

$$
\boxed{\sup_{0\le\tau\le T}\|v(kT+\tau)-v_p(\tau)\|
\le e^{-kL_p/(2a)}\|v(0)-v_p(0)\|.}
$$

对 play 也有相同差，因为输入一致。故持续产生塑性滑动的唯一周期响应是从全部初始状态逐圈指数吸引的。

还可给速度的纯输入几何下界。令

$$
\rho=\inf_{c\in H}\sup_{0\le t\le T}\|r(t)-c\|
$$

为输入轨迹的最小包围球半径。上确界函数关于 $c$ 连续（甚至 1-Lipschitz）且当 $\|c\|\to\infty$ 时趋向无穷，因此在有限维达到极小值。交集为空当且仅当 $\rho>a$。对周期 $u_p$，任意时刻的位移至初值不超过从任一方向走到该时刻的路径长度，故

$$
\|u_p(t)-u_p(0)\|
\le \min\{\operatorname{Var}_{[0,t]}u_p,\operatorname{Var}_{[t,T]}u_p\}
\le L_p/2.
$$

于是 $\sup_t\|r(t)-u_p(0)\|\le a+L_p/2$，所以

$$
\boxed{L_p\ge2(\rho-a),\qquad
e^{-kL_p/(2a)}\le e^{-k(\rho-a)/a}.}
$$

这给出由输入轨迹是否超出任何半径 $a$ 的包围球所决定的显式吸引速度下界，不需要预先计算该周期解。

## 166.4 弹性交集非空：全部周期解及逐圈收敛

假设 $D_*\ne\varnothing$。固定任意 $c\in D_*$，参考弹性解为 $u_c=c,v_c=r-c$。第2节微分不等式给

$$
\frac12\frac d{dt}\|u(t)-c\|^2
\le-\frac{\|u'(t)\|}{2a}\|u(t)-c\|^2,
$$

因为同输入差 $v-v_c=-(u-c)$ 而 $u_c'=0$。若 $u$ 为周期解，积分一圈左端等于零，故 $\|u'\|\|u-c\|^2=0$ 几乎处处；于是 $u'=0$ 在 $u\ne c$ 处几乎处处。在 $u=c$ 的集合上绝对连续函数导数也几乎处处为零（第165章的坐标零集论证）。故 $u$ 为常数，属于 $D_*$。反向已在第3节证明。因此全部周期响应由交集准确刻画：

$$
\boxed{\mathcal P\text{ 的不动点集合 }
=\{r(0)-c:c\in D_*\}.}
$$

接下来证明每个初始状态逐圈收敛到其中某一个，不要求固定点唯一。令 $v_k=\mathcal P^k(v_0)$，由非扩张性，对任意固定点 $z$，数列 $\|v_k-z\|$ 非增。固定某个参考 $z=r(0)-c$。由于 $C$ 紧，取子列 $v_{k_j}\to\bar v$；映射连续性给 $\mathcal P(v_{k_j})\to\mathcal P(\bar v)$。又 $\|v_k-z\|$ 存在极限，故 $\|\bar v-z\|=\|\mathcal P(\bar v)-z\|$。从初始 $\bar v$ 的一圈轨道，与参考弹性解比较，刚才的微分不等式积分左端恰为零，仍推出其 play 在整圈恒定，故 $\mathcal P(\bar v)=\bar v$。

现在以固定点 $\bar v$ 为比较状态，$\|v_k-\bar v\|$ 非增，而选定子列距离趋零，所以全部 $v_k\to\bar v$。同输入非扩张将圈首收敛提升为每圈一致收敛：令 $\bar c=r(0)-\bar v\in D_*$，

$$
\sup_{0\le\tau\le T}\|u(kT+\tau)-\bar c\|
=\sup_\tau\|v(kT+\tau)-(r(\tau)-\bar c)\|
\le\|v_k-\bar v\|\longrightarrow0.
$$

这里不声称 $\bar c$ 一定是初始 play 状态到交集的某个度量投影，也不声称在此分支仍有统一正指数速度。有限维紧性在这一步被实际使用；在无限维球不具备该紧性时不能直接照搬这一证明。

## 166.5 每圈功的收敛及两类长期响应

对实际第 $k$ 圈定义输入功

$$
W_k=\int_0^T\langle v(kT+\tau),r'(\tau)\rangle d\tau .
$$

绝对连续周期输入的导数在平移一个周期后几乎处处相同，所以这确实是实际那一圈的功。若 $D_*=\varnothing$，比较唯一周期解的功 $W_p$，有

$$
|W_k-W_p|\le \operatorname{Var}_{[0,T]}r\,
\sup_\tau\|v(kT+\tau)-v_p(\tau)\|.
$$

第3节使右端指数趋零。而第163章能量等式和 stop 周期性给

$$
W_p=aL_p\ge2a(\rho-a)>0.
$$

这把周期塑性吸引的指数因子 $e^{-L_p/(2a)}$ 与每圈耗散量 $W_p$ 直接联系起来。

若 $D_*\ne\varnothing$，第4节给每圈一致趋于某个 $r-\bar c$。其周期功

$$
\int_0^T\langle r-\bar c,r'\rangle dt
=\frac12\big(\|r(T)-\bar c\|^2-\|r(0)-\bar c\|^2\big)=0.
$$

故同样以一致收敛估计得 $W_k\to0$。进一步每圈 stop 储能差 $\frac12(\|v((k+1)T)\|^2-\|v(kT)\|^2)\to0$，由第163章的精确功等式知实际 play 在每圈的变差 $\operatorname{Var}_{[kT,(k+1)T]}u\to0$。这一结论比仅知圈首收敛更强：它还说明每圈累计的塑性运动最终消失。

## 习题

<div data-mb-exercise="ch166-ex01">

建立周期映射的非扩张性及周期解存在，说明有限维的作用。

</div>

<div data-mb-exercise="ch166-ex02">

证明球形法锥加强距离估计及其指数积分形式。

</div>

<div data-mb-exercise="ch166-ex03">

当弹性交集为空时证明周期解唯一、逐圈全状态吸引，并以最小包围球半径建立塑性路径长度下界。

</div>

<div data-mb-exercise="ch166-ex04">

当弹性交集非空时，证明所有周期响应均为恒定 play，并用有限维紧性及 Fejér 距离证明每个初值逐圈收敛。

</div>

<div data-mb-exercise="ch166-ex05">

证明两类情况下每圈输入功的长期规律，包括超临界塑性功的正下界及弹性情形每圈 play 变差趋零。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十六章)
