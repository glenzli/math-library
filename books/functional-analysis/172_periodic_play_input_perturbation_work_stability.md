# 第一百七十二章 周期 Play 的输入扰动、长期轨道稳定性与循环功

上一章比较同一输入的连续和离散周期扫掠，用非线性收缩控制长期网格误差。实际应用还常希望改变输入曲线，例如振幅、形状或采样插值发生小变化。两个输入的时间导数未必接近，因而仅依赖输入速度差的稳定性并不充分。本章在固定凸屈服集下比较不同周期输入，给出变差意义与一致意义两种一圈稳定性，并将它们转化为周期轨道及耗散误差。

## 172.1 固定空间中的 stop 方程及输入差

设 $C\subset\mathbb R^d$ 为包含零、非空内部的紧凸体，直径 $D>0$。两输入 $r,\widetilde r$ 均在有限区间绝对连续，且为相同周期 $T$ 的函数。以 stop 状态 $v=r-u\in C$ 描述 play，连续方程等价于

$$
r'(t)-v'(t)\in N_C(v(t)),\qquad v(0)=v_0\in C.
$$

这里 $u'=r'-v'\in N_C(v)$。不同输入的 stop 方程都在同一个固定域 $C$ 上，故可以直接比较不同初始 stop 值，不需要先比较不同移动集合中的初始可行性。若给输入整体加常向量，$r'$ 不变，所以 stop 轨道完全不变，play 轨道则相应平移。

记两输入之一圈变差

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

由于 $w(0)=w(T)=0$，有 $\delta\le\zeta$。记相应 stop 解为 $v,\widetilde v$，差 $z=v-\widetilde v$。由法锥单调性，

$$
\frac12(\|z\|^2)'=\langle z,r'-\widetilde r'\rangle
-\langle v-\widetilde v,u'-\widetilde u'\rangle
\le\langle z,w'\rangle.
$$

从右侧取范数界，先用 $\sqrt{\|z\|^2+\epsilon^2}$ 避免在零距离除零，再积分并令 $\epsilon\downarrow0$，得对 $0\le t\le T$ 的速度差稳定性

$$
\boxed{\|v(t)-\widetilde v(t)\|\le\|v_0-\widetilde v_0\|+
\int_0^t\|r'-\widetilde r'\|ds.}
$$

该估计仅需同一个固定屈服集和绝对连续输入，不依赖严格凸性。当两输入很接近但时间导数差很大时，则需要另一个估计。

## 172.2 一致输入扰动下的平方根稳定性

第1节保留未取绝对值的导数配对。绝对连续函数分部积分给

$$
\frac12(\|z(t)\|^2-\|z(0)\|^2)
\le\langle z(t),w(t)\rangle-\int_0^t\langle z',w\rangle ds,
$$

因为 $w(0)=0$。由第157章连续扫掠速度估计 $\|u'\|\le\|r'\|$，有 $\|v'\|=\|r'-u'\|\le2\|r'\|$；类似适用于另一个输入。因此 $\int_0^T\|z'\|\le2(V+\widetilde V)$。同时 $v,\widetilde v\in C$，所以 $\|z(t)\|\le D$。据此统一估计

$$
\boxed{\|z(t)\|^2\le\|z(0)\|^2+
2\delta[D+2(V+\widetilde V)]\quad(0\le t\le T).}
$$

在周期结束 $t=T$，因为 $w(T)=0$，末端项消失，还得到更精细的圈末界

$$
\|z(T)\|^2\le\|z(0)\|^2+4\delta(V+\widetilde V).
$$

所以不同输入在一致范数中小扰动，且变差有统一上界时，即便输入速度差的积分不趋零，也仍有连续依赖的平方根尺度。这里的 $\delta$ 指锚定后的输入差，正好忽略不影响 stop 的整体平移常量。

令 $P_r^v,P_{\widetilde r}^v:C\to C$ 为两个 stop 一圈映射。对同一个初值，第1–2节得它们的一致末端误差证书

$$
\sup_{a\in C}\|P_r^v(a)-P_{\widetilde r}^v(a)\|
\le e:=\min\{\zeta,\,2\sqrt{\delta(V+\widetilde V)}\}.
$$

相同初值的整圈路径误差上界则可取

$$
e_{\rm path}=\min\{\zeta,\sqrt{2\delta[D+2(V+\widetilde V)]}\}.
$$

两者都是确定性上界；在 $\zeta$ 与 $\delta$ 同时已知的情况下，可以取较好的一个，而不是假设它们等价。

## 172.3 几何间隙随输入的稳定性

固定 stop 初值 $a\in C$ 等价于初始 play 值 $r(0)-a$。第171章的几何间隙可换写为

$$
\Delta_r=\min_{a\in C}\max_{t\in[0,T]}
\operatorname{dist}(a+r(t)-r(0),C).
$$

实际因 $\operatorname{dist}(r(0)-a,r(t)-C)=\operatorname{dist}(a+r(t)-r(0),C)$，两个定义相同。距离至集合是1-Lipschitz，故对任意 $a$，两个输入在各时刻的相应距离差不超过 $\delta$；先取最大，再取最小，得

$$
\boxed{|\Delta_r-\Delta_{\widetilde r}|\le\delta.}
$$

若基准输入间隙 $\Delta_r>0$ 且 $\delta<\Delta_r$，则扰动输入也保持正间隙，所以都处在无弹性交集的塑性周期区域。在严格凸条件下由第168章得到二者唯一周期轨道。这条几何估计不涉及输入速度，也不依赖上节平方根误差。对接近零间隙的输入，不应无条件认为微小扰动仍保留原来的周期唯一性条件。

## 172.4 不随圈数累积的输入误差

进一步假设 $C$ 的中点内缩满足第171章的幂型条件 $\delta_C(s)\ge\beta s^p,\ p>2$，基准输入 $\Delta_r>0$。第171章在 play 初值空间得出的全初值收缩，经过等距坐标变换 $a\mapsto r(0)-a$ 立即适用于 stop 一圈映射：

$$
\|P_r^v(a)-P_r^v(b)\|\le\|a-b\|-c\|a-b\|^{p-1},
$$

其中 $c>0$ 由第171章的 $\beta,p,D,\Delta_r$ 明确确定。将第2节的一圈误差 $e$ 代入第171章递推，则从相同 stop 初值出发，任意圈的末端状态差均不超过 $R_e=(e/c)^{1/(p-1)}$。圈内任意时刻：先比较同一扰动输入下不同初值（非扩张），再用相同初值的两输入路径误差 $e_{\rm path}$，得到

$$
\sup_{t\ge0}\|v(t)-\widetilde v(t)\|\le R_e+e_{\rm path}.
$$

假设两个输入都具有周期固定点（由 Brouwer 保证），记其 stop 初值为 $a,\widetilde a$。不需先证明扰动输入唯一性，即可从固定点等式和收缩直接得

$$
\|a-\widetilde a\|\le e+\|a-\widetilde a\|-c\|a-\widetilde a\|^{p-1},
\qquad \|a-\widetilde a\|\le R_e.
$$

故整个周期轨道的 stop 差亦不超过 $R_e+e_{\rm path}$。若 $\zeta\to0$，主要误差阶可取 $O(\zeta^{1/(p-1)})$；若只知 $\delta\to0$ 且两个变差一致有界，则取 $O(\delta^{1/[2(p-1)]})$。对 $p=2$ 的二次内缩情形，独立使用第170章的线性一圈收缩 $q=e^{-2\beta\Delta_r}<1$，相应半径为 $e/(1-q)$，得线性速度差或平方根一致差的界。所有长时间界针对相同周期输入不断重复的情形；若按圈改变输入且仍有统一末端误差证书，递推仍可用，但不能再把该非周期轨道称为固定扰动输入的周期轨道。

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

令 $C_{\max}=\max_{v\in C}\|v\|<\infty$，直接估计第二项不超过 $C_{\max}\zeta$。更重要的是，还可通过分部积分（$w(0)=w(T)=0$）写为 $-\int\langle\widetilde v_p',w\rangle$，故模不超过 $2\widetilde V\delta$。综上，

$$
\boxed{|W-\widetilde W|\le
V\|v_p-\widetilde v_p\|_\infty+\min(C_{\max}\zeta,\,2\widetilde V\delta).}
$$

因此即便速度差不趋零，若 $\delta\to0$、变差一致有界、基准输入间隙固定为正且几何内缩条件固定，前节周期状态误差趋零就保证循环耗散收敛。若基准输入变化使间隙趋零，常数 $c$ 或 $1-q$ 会退化，需另行分析。该功差证明也说明为何不能只由连续轨道的逐点位置比较推出总变差等更强的结论：这里利用了输入功本身的双线性积分结构及周期储能项的完全抵消。

## 习题

<div data-mb-exercise="ch172-ex01">

从固定域 stop 方程和法锥单调性推导速度差稳定性，并解释锚定输入差为何适当。

</div>

<div data-mb-exercise="ch172-ex02">

用分部积分证明一致输入扰动的全圈平方根稳定性和更精细的周期末端界。

</div>

<div data-mb-exercise="ch172-ex03">

验证几何间隙的 stop 坐标表达及 $|\Delta_r-\Delta_{\widetilde r}|\le\delta$，给出保持正间隙的充分条件。

</div>

<div data-mb-exercise="ch172-ex04">

将一圈误差证书代入非线性收缩，证明两输入周期轨道和长时间轨道误差。分别讨论幂型与二次内缩。

</div>

<div data-mb-exercise="ch172-ex05">

证明循环功差的两个互补估计，并给出仅一致输入收敛、变差有界时的耗散收敛条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十二章)
