# 第一百七十二章 周期 Play 的输入扰动、长期轨道稳定性与循环功

第171章利用非线性收缩估计，研究同一输入对应的连续及离散周期扫掠轨道。对于不同输入路径，导数之差未必随一致范数误差趋零。本章研究固定凸屈服集上周期输入的扰动问题，分别建立关于输入速度差的稳定性估计及关于一致范数扰动的稳定性估计，并导出长时间状态误差与周期耗散误差。

## 172.1 固定空间中的 stop 方程及输入差

设 $C\subset\mathbb R^d$ 为包含零且具有非空内部的紧凸体，直径 $D>0$。设输入 $r,\widetilde r$ 均为 $T>0$ 周期函数，并在每个有限时间区间绝对连续。以 stop 状态 $v=r-u$ 描述 play，在所有时刻要求 $v(t)\in C$，而以下导数包含式在几乎处处的时刻成立：

$$
r'(t)-v'(t)\in N_C(v(t)),\qquad v(0)=v_0\in C.
$$

这里 $u'=r'-v'\in N_C(v)$。不同输入的 stop 方程都在同一个固定域 $C$ 上，故可直接比较不同初始 stop 值，无须比较不同移动集合中的初始可行性。若将输入整体平移一个常向量，$r'$ 不变，所以 stop 轨道完全不变，play 轨道则相应平移。

记两个输入的单周期变差

$$
V=\int_0^T\|r'\|dt,\qquad
\widetilde V=\int_0^T\|\widetilde r'\|dt,
$$

锚定输入差

$$
w(t)=[r(t)-r(0)]-[\widetilde r(t)-\widetilde r(0)],\qquad
\delta=\|w\|_{\infty,[0,T]},\quad
\zeta=\int_0^T\|r'-\widetilde r'\|dt.
$$

由于 $w(0)=w(T)=0$，对任意 $t$ 可分别由两端积分得 $\|w(t)\|\le\min(\int_0^t\|w'\|,\int_t^T\|w'\|)\le\zeta/2$，故事实上 $\delta\le\zeta/2$。反向不成立：在任意基准输入 $r$ 上叠加 $\widetilde r_n(t)=r(t)+n^{-1}\sin(2\pi nt/T)e$，其中 $e$ 为固定单位向量，则 $\delta_n=1/n\to0$，而 $\zeta_n=4$，且两输入变差一致有界。记相应 stop 解为 $v,\widetilde v$，差 $z=v-\widetilde v$，由固定法锥的单调性得

$$
\frac12(\|z\|^2)'=\langle z,r'-\widetilde r'\rangle
-\langle v-\widetilde v,u'-\widetilde u'\rangle
\le\langle z,w'\rangle.
$$

估计右侧内积的绝对值，先用 $\sqrt{\|z\|^2+\epsilon^2}$ 避免在距离为零时作除法，再积分并令 $\epsilon\downarrow0$，得对 $0\le t\le T$ 的速度差稳定性

$$
\boxed{\|v(t)-\widetilde v(t)\|\le\|v_0-\widetilde v_0\|+
\int_0^t\|r'-\widetilde r'\|ds.}
$$

该估计仅需同一个固定屈服集和绝对连续输入，不依赖严格凸性。当两输入的一致范数距离较小但速度差的积分较大时，则需要相应的一致范数估计。

## 172.2 一致输入扰动下的平方根稳定性

将第1节的微分不等式积分并保留内积形式。绝对连续函数分部积分给

$$
\frac12(\|z(t)\|^2-\|z(0)\|^2)
\le\langle z(t),w(t)\rangle-\int_0^t\langle z',w\rangle ds,
$$

因 $w(0)=0$，初始边界项为零。由第157章速度控制，$\|u'\|\le\|r'\|$，故 $\|v'\|=\|r'-u'\|\le2\|r'\|$，对另一输入同样成立。于是 $\int_0^T\|z'\|\le2(V+\widetilde V)$。同时 $v,\widetilde v\in C$，所以 $\|z(t)\|\le D$。这里还可采用更精确的速度控制：在几乎处处的共同有效时刻，$u'\in N_C(v)$，由167.1节的切向正交性 $\langle u',v'\rangle=0$，故 $\|r'\|^2=\|v'\|^2+\|u'\|^2$，从而 $\|v'\|\le\|r'\|$。本节以下采用前述较宽松但有效的系数2，以便与原有误差证书对应。代入分部积分配对，得

$$
\boxed{\|z(t)\|^2\le\|z(0)\|^2+
2\delta[D+2(V+\widetilde V)]\quad(0\le t\le T).}
$$

在周期结束 $t=T$，因为 $w(T)=0$，末端项消失，还得到更精细的周期末界

$$
\|z(T)\|^2\le\|z(0)\|^2+4\delta(V+\widetilde V).
$$

故不同输入在一致范数下的扰动较小，且变差具有一致上界时，即便输入速度差的积分不趋于零，仍可得到平方根稳定性估计。这里的 $\delta$ 指锚定后的输入差，消除不影响 stop 的整体平移常量。

令 $P_r^v,P_{\widetilde r}^v:C\to C$ 为两个 stop 单周期映射。对同一个初值，第1–2节得它们的一致末端误差估计

$$
\sup_{a\in C}\|P_r^v(a)-P_{\widetilde r}^v(a)\|
\le e:=\min\{\zeta,\,2\sqrt{\delta(V+\widetilde V)}\}.
$$

相同初值的整个周期路径误差上界则可取

$$
e_{\rm path}=\min\{\zeta,\sqrt{2\delta[D+2(V+\widetilde V)]}\}.
$$

两者都是显式上界；在 $\zeta$ 与 $\delta$ 同时已知的情况下，可以分别取二者的较小上界，不需要假定两类扰动大小等价。

## 172.3 几何间隙随输入的稳定性

固定 stop 初值 $a\in C$ 等价于初始 play 值 $r(0)-a$。第171章的几何间隙可换写为

$$
\Delta_r=\min_{a\in C}\max_{t\in[0,T]}
\operatorname{dist}(a+r(t)-r(0),C).
$$

事实上，由于 $\operatorname{dist}(r(0)-a,r(t)-C)=\operatorname{dist}(a+r(t)-r(0),C)$，两个定义等价。距离至集合为 1-Lipschitz，故对任意 $a$，两个输入在各时刻的相应距离差不超过 $\delta$；先取最大，再取最小，得

$$
\boxed{|\Delta_r-\Delta_{\widetilde r}|\le\delta.}
$$

若基准输入间隙 $\Delta_r>0$ 且 $\delta<\Delta_r$，则 $\Delta_{\widetilde r}\ge\Delta_r-\delta>0$，故二者均无弹性交集；在严格凸假设下由第168章知周期解唯一。该充分条件涉及输入路径而非速度差。临界情形确实可能因任意小扰动丧失唯一性：取 $C=[-1,1]$，周期三角波在一周期内从0线性增至2再回0，其弹性交集为 $\{1\}$，故常值 play 周期解唯一。将峰值改为 $2-\eta$（$0<\eta<1$）并保持相同分段时间，则锚定一致输入误差为 $\eta$，弹性交集变为 $[1-\eta,1]$，存在无限多个常值周期响应。

## 172.4 不随圈数累积的输入误差

进一步假设 $C$ 的中点内缩满足第171章的幂型条件 $\delta_C(s)\ge\beta s^p,\ p>2$，基准输入 $\Delta_r>0$。第171章在 play 初值空间得出的任意初值收缩，经过等距坐标变换 $a\mapsto r(0)-a$ 立即适用于 stop 单周期映射：

$$
\|P_r^v(a)-P_r^v(b)\|\le\|a-b\|-c\|a-b\|^{p-1},
$$

其中 $c>0$ 由第171章的 $\beta,p,D,\Delta_r$ 明确确定。将第2节的单周期误差 $e$ 代入第171章递推，则从相同 stop 初值出发，任意周期的末端状态差均不超过 $R_e=(e/c)^{1/(p-1)}$。对任一周期内的时刻，先比较同一扰动输入下不同初值（非扩张），再采用相同初值时的两输入路径误差 $e_{\rm path}$，得到

$$
\sup_{t\ge0}\|v(t)-\widetilde v(t)\|\le R_e+e_{\rm path}.
$$

由周期映射的连续性及紧凸集 $C$ 的不动点定理，两个输入均有周期固定点；基准输入因幂型内缩和正间隙而具有唯一固定点。任选相应 stop 周期初值 $a,\widetilde a$，则固定点恒等式为 $a=P_r^v(a)$、$\widetilde a=P_{\widetilde r}^v(\widetilde a)$。加减 $P_r^v(\widetilde a)$ 并使用基准映射的非线性收缩与两映射的一致误差，得

$$
\|a-\widetilde a\|\le e+\|a-\widetilde a\|-c\|a-\widetilde a\|^{p-1},
\qquad \|a-\widetilde a\|\le R_e.
$$

故整个周期轨道的 stop 差亦不超过 $R_e+e_{\rm path}$。若 $\zeta\to0$，主要误差阶可取 $O(\zeta^{1/(p-1)})$；若只知 $\delta\to0$ 且两个输入的变差一致有界，则取 $O(\delta^{1/[2(p-1)]})$。对 $p=2$ 的二次内缩情形，独立使用第170章的线性单周期收缩 $q=e^{-2\beta\Delta_r}<1$，相应半径为 $e/(1-q)$，得线性速度差或平方根一致差的界。所有长时间界针对相同周期输入不断重复的情形；若逐周期改变输入且仍有统一末端误差估计，递推仍可用，但不能再把该非周期轨道称为固定扰动输入的周期轨道。

## 172.5 循环输入功对一致输入扰动稳定

记一圈周期 stop 轨道为 $v_p,\widetilde v_p$。其循环输入功

$$
W=\int_0^T\langle v_p,r'\rangle dt,\qquad
\widetilde W=\int_0^T\langle\widetilde v_p,\widetilde r'\rangle dt
$$

由第163章的能量平衡和周期性恰等于相应塑性支持函数耗散。分解功差，

$$
W-\widetilde W
=\int_0^T\langle v_p-\widetilde v_p,r'\rangle dt
+\int_0^T\langle\widetilde v_p,w'\rangle dt.
$$

记 $C_{\max}=\max_{v\in C}\|v\|<\infty$，由积分的绝对值估计，第二项不超过 $C_{\max}\zeta$。另一方面因 $w(0)=w(T)=0$，通过绝对连续分部积分将其写为 $-\int_0^T\langle\widetilde v_p',w\rangle dt$。利用第2节的速度上界，绝对值不超过 $2\widetilde V\delta$；若使用由切向正交性得到的精确速度界，事实上可将此项进一步减至 $\widetilde V\delta$。原有较宽松的估计仍成立。综上

$$
\boxed{|W-\widetilde W|\le
V\|v_p-\widetilde v_p\|_\infty+\min(C_{\max}\zeta,\,2\widetilde V\delta).}
$$

因此即便速度差不趋于零，若 $\delta\to0$、变差一致有界、基准输入间隙固定为正且几何内缩条件固定，前节周期状态误差趋于零就保证循环耗散收敛。若基准输入变化使间隙趋于零，常数 $c$ 或 $1-q$ 会退化，需另行分析。该功差证明也说明为何不能只由连续轨道的逐点位置比较推出总变差等更强的结论：这里依赖于输入功本身的双线性积分结构及周期储能项的完全抵消。

## 习题

<div data-mb-exercise="ch172-ex01">

从固定域 stop 方程和法锥单调性推导速度差稳定性，并解释锚定输入差为何适当。

</div>

<div data-mb-exercise="ch172-ex02">

用分部积分证明一致输入扰动的全周期平方根稳定性和更精细的周期末端界。

</div>

<div data-mb-exercise="ch172-ex03">

验证几何间隙的 stop 坐标表达及 $|\Delta_r-\Delta_{\widetilde r}|\le\delta$，给出保持正间隙的充分条件。

</div>

<div data-mb-exercise="ch172-ex04">

将单周期误差估计代入非线性收缩，证明两输入周期轨道和长时间轨道误差。分别讨论幂型与二次内缩。

</div>

<div data-mb-exercise="ch172-ex05">

证明循环功差的两个互补估计，并给出仅一致输入收敛、变差有界时的耗散收敛条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十二章)
