# 第一百六十六章 一般周期输入下球形 Play 的弹性交集、塑性唯一性与逐圈吸引

上一章建立平面圆周输入下的周期响应及其吸引估计。本章推广至有限维球形屈服集上的一般绝对连续周期输入。长期响应的分类由移动球在一个周期内的交集决定：交集非空时存在弹性周期响应，交集为空时则存在唯一具有持续塑性运动的周期响应，并从任意可行初值逐周期收敛。

## 166.1 周期映射及周期解存在

设 $H=\mathbb R^d$、$C=a\overline B$、$a>0$，输入 $r:[0,\infty)\to H$ 在任意有限时间区间上绝对连续，周期为 $T>0$。令 $u=r-v$ 和 $v$ 满足上一章的 Play–Stop 包含式。每个初始 stop 状态 $v_0\in C$ 对应唯一解，由第163章同输入的初值稳定性得

$$
\|v(t;v_0)-v(t;\widetilde v_0)\|\le\|v_0-\widetilde v_0\|.
$$

定义周期映射 $\mathcal P:C\to C$ 为 $\mathcal P(v_0)=v(T;v_0)$。该映射非扩张且连续，将有限维闭球映入自身。Brouwer 不动点定理（这里使用有限维拓扑不动点定理作为输入）保证存在至少一个不动点 $v_p^0$。由输入的周期性及解的唯一性，从固定点出发的 stop 解 $v_p(t+T)=v_p(t)$；play 解 $u_p=r-v_p$ 也为周期。反之，任意周期解的初始状态均为 $\mathcal P$ 的不动点。不动点的存在不直接保证其唯一性或各初值的收敛性。

## 166.2 球形法锥的加强距离控制

对同一输入对应的两个解 $(u,v)$、$(\widetilde u,\widetilde v)$，记 $d(t)=\|v(t)-\widetilde v(t)\|$。若 $u'\ne0$，则 $\|v\|=a$ 且 $u'=(\|u'\|/a)v$。故

$$
\langle v-\widetilde v,u'\rangle
=\frac{\|u'\|}{a}(a^2-\langle v,\widetilde v\rangle)
\ge\frac{\|u'\|}{2a}d(t)^2,
$$

因为 $\|\widetilde v\|\le a$。当 $u'=0$，上述估计亦成立。交换两个解同理得
$\langle\widetilde v-v,\widetilde u'\rangle\ge\frac{\|\widetilde u'\|}{2a}d(t)^2$。相加并使用 $v'-\widetilde v'=-(u'-\widetilde u')$，得到几乎处处

$$
\frac{d}{dt}d(t)^2\le
-\frac{\|u'\|+\|\widetilde u'\|}{a}d(t)^2 .
$$

由绝对连续性，乘以指数积分因子并积分得

$$
\boxed{d(t)\le d(0)\exp\left[-\frac{\operatorname{Var}_{[0,t]}u+
\operatorname{Var}_{[0,t]}\widetilde u}{2a}\right].}
$$

该估计将收缩程度与两条 play 轨道的塑性路径长度直接联系起来，强于一般凸集上的非扩张估计。证明仅涉及平方距离的微分不等式，无须在零距离处作除法。

## 166.3 弹性交集为空：唯一周期解与指数级逐圈吸引

定义周期弹性交集

$$
D_*=\bigcap_{0\le t\le T}(r(t)-C)=
\{c\in H:\|r(t)-c\|\le a\ \text{对所有 }t\}.
$$

若 $c\in D_*$，则 $u(t)\equiv c$、$v(t)=r(t)-c$ 满足可行性条件且为弹性周期解（$u'=0$）。反之，任意 play 状态在一个周期内变差为零的周期解均为常值 $c\in D_*$。

假设 $D_*=\varnothing$。由第1节知存在周期解 $(u_p,v_p)$，必有

$$
L_p=\operatorname{Var}_{[0,T]}u_p>0
$$

否则周期 play 的常值将属于该交集。比较任意初始解与参考周期解，在第2节指数中仅保留参考周期轨道的变差，令 $t=kT$ 得

$$
\|v(kT)-v_p(0)\|\le
e^{-kL_p/(2a)}\|v(0)-v_p(0)\|.
$$

因此 $\mathcal P$ 的不动点唯一：若存在另一个不动点，将其代入左端，两周期轨道的圈首距离保持不变，而右端趋零，故两不动点相同。由同输入非扩张，同一上界还适用于每周期内的整个轨道：

$$
\boxed{\sup_{0\le\tau\le T}\|v(kT+\tau)-v_p(\tau)\|
\le e^{-kL_p/(2a)}\|v(0)-v_p(0)\|.}
$$

由于输入相同，play 输出差具有相同范数。故持续产生塑性滑动的唯一周期响应对全部可行初值具有逐周期指数吸引性。

以下给出仅依赖输入轨迹几何性质的衰减率下界。令

$$
\rho=\inf_{c\in H}\sup_{0\le t\le T}\|r(t)-c\|
$$

称为输入轨迹的最小包围球半径。定义中的上确界函数关于 $c$ 为 1-Lipschitz 连续且当 $\|c\|\to\infty$ 时趋向无穷，故在有限维空间上达到极小值。交集为空当且仅当 $\rho>a$。对周期 $u_p$，由周期性知各时刻与初值的距离不超过从周期首、尾两端至该点的路径长度的较小者，故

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

由此获得关于输入轨迹超出半径 $a$ 包围球的程度的衰减率下界，无须预先求得周期解。

## 166.4 弹性交集非空：全部周期解及逐圈收敛

假设 $D_*\ne\varnothing$。固定任意 $c\in D_*$，参考弹性解为 $u_c=c,v_c=r-c$。第2节微分不等式给

$$
\frac12\frac d{dt}\|u(t)-c\|^2
\le-\frac{\|u'(t)\|}{2a}\|u(t)-c\|^2,
$$

因为同输入差 $v-v_c=-(u-c)$ 而 $u_c'=0$。当 $u$ 为周期解，对一周期积分，左端为零，因此 $\|u'\|\|u-c\|^2=0$ 几乎处处；于是 $u'=0$ 在 $u\ne c$ 处几乎处处。在 $u=c$ 的集合上绝对连续函数的导数同样几乎处处为零（第165章的坐标零集论证）。故 $u$ 为常数，属于 $D_*$。充分性由第3节可知。因此全部周期响应的不动点集由交集刻画：

$$
\boxed{\mathcal P\text{ 的不动点集合 }
=\{r(0)-c:c\in D_*\}.}
$$

以下证明任意初值均逐周期收敛至一个不动点，且无须假设不动点唯一。令 $v_k=\mathcal P^k(v_0)$，由非扩张性，对任意固定点 $z$，数列 $\|v_k-z\|$ 非增。选定参考不动点 $z=r(0)-c$。由于 $C$ 紧，取收敛子列 $v_{k_j}\to\bar v$；由映射的连续性得 $\mathcal P(v_{k_j})\to\mathcal P(\bar v)$。又 $\|v_k-z\|$ 存在极限，故 $\|\bar v-z\|=\|\mathcal P(\bar v)-z\|$。从初始 $\bar v$ 的一圈轨道，与参考弹性解比较，上述微分不等式在该周期上的积分左端为零，同理可得其 play 状态在该周期内恒定，故 $\mathcal P(\bar v)=\bar v$。

再以不动点 $\bar v$ 为比较状态，$\|v_k-\bar v\|$ 非增，而沿选定子列趋零，因此全序列 $v_k\to\bar v$。同输入非扩张将周期首点收敛推广至每周期内的一致收敛：令 $\bar c=r(0)-\bar v\in D_*$，

$$
\sup_{0\le\tau\le T}\|u(kT+\tau)-\bar c\|
=\sup_\tau\|v(kT+\tau)-(r(\tau)-\bar c)\|
\le\|v_k-\bar v\|\longrightarrow0.
$$

该结论不要求 $\bar c$ 为初值在交集上的度量投影，也未给出此情形下的统一正指数衰减率。证明依赖有限维闭球的紧性；在无限维球不具备该紧性时不能直接采用上述紧性论证。

## 166.5 每圈功的收敛及两类长期响应

对第 $k$ 个周期定义输入功

$$
W_k=\int_0^T\langle v(kT+\tau),r'(\tau)\rangle d\tau .
$$

绝对连续周期输入的导数具有周期平移不变性，因而几乎处处等于原导数，故上式为相应实际周期的功。若 $D_*=\varnothing$，与唯一周期解的功 $W_p$比较，有

$$
|W_k-W_p|\le \operatorname{Var}_{[0,T]}r\,
\sup_\tau\|v(kT+\tau)-v_p(\tau)\|.
$$

由第3节的指数估计可知右端指数趋零。而第163章能量恒等式及 stop 的周期性得

$$
W_p=aL_p\ge2a(\rho-a)>0.
$$

由此将周期塑性吸引的指数因子 $e^{-L_p/(2a)}$ 与每圈耗散量 $W_p$ 联系起来。

若 $D_*\ne\varnothing$，由第4节知每周期上的状态一致趋于某个弹性周期轨道 $r-\bar c$。其周期功为

$$
\int_0^T\langle r-\bar c,r'\rangle dt
=\frac12\big(\|r(T)-\bar c\|^2-\|r(0)-\bar c\|^2\big)=0.
$$

由一致收敛同理得 $W_k\to0$。进一步，每周期 stop 储能差 $\frac12(\|v((k+1)T)\|^2-\|v(kT)\|^2)\to0$，由第163章能量恒等式得实际 play 在每圈的变差 $\operatorname{Var}_{[kT,(k+1)T]}u\to0$。故除周期首点收敛之外，每周期的塑性路径长度也趋于零。

## 习题

<div data-mb-exercise="ch166-ex01">

证明周期映射的非扩张性及周期解的存在性，说明有限维的作用。

</div>

<div data-mb-exercise="ch166-ex02">

证明球形法锥加强型距离估计及其指数积分形式。

</div>

<div data-mb-exercise="ch166-ex03">

当弹性交集为空时证明周期解的唯一性和全状态的逐周期吸引性，并以最小包围球半径建立塑性路径长度下界。

</div>

<div data-mb-exercise="ch166-ex04">

当弹性交集非空时，证明所有周期响应均为常值 play，并用有限维紧性及 Fejér 单调性证明每个初值逐周期收敛。

</div>

<div data-mb-exercise="ch166-ex05">

证明两类情况下每周期输入功的渐近性质，包括超临界塑性功的正下界及弹性情形每周期 play 变差趋零。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十六章)
