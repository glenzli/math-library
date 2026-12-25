# 第一百六十七章 一般凸屈服集的周期 Play：等距刚性、逐圈收敛与剩余记忆

球形屈服集有特别强的法锥收缩性。但是即使换成带棱角的凸集，周期扫掠也并不是任意一个非扩张动力系统：只要两个解在一整个时段内距离不减，它们就具有完全相同的 play 速度。这一等距刚性足以推出有限维中任意初值的逐圈收敛，还精确解释塑性周期解为什么可能保留一部分初始记忆。

## 167.1 任意凸集上的等距刚性

本章首先设 $H=\mathbb R^d$，$C\subset H$ 非空紧凸，$0\in C$，输入 $r$ 在有限时段上绝对连续。沿用第163章存在唯一性：每个 $v_0\in C$ 决定绝对连续 stop 状态 $v$ 和 play 状态 $u=r-v$，满足

$$
v(t)\in C,\qquad u'(t)\in N_C(v(t))\quad\text{a.e.}
$$

用 $(\widetilde u,\widetilde v)$ 表示同一输入的另一解。两法锥不等式给出

$$
\tfrac12(\|v-\widetilde v\|^2)'
=-\langle u',v-\widetilde v\rangle
-\langle\widetilde u',\widetilde v-v\rangle\le0 .
$$

因此距离是非增的。下面考虑一个有正长度的区间 $[a,b]$，且假设已知端点距离相等，于是整段距离恒定。上式两个带负号的量各自非负，因而几乎处处

$$
\langle u',v-\widetilde v\rangle
=\langle\widetilde u',\widetilde v-v\rangle=0.
$$

这使法锥关系交叉成立：$u'\in N_C(\widetilde v)$ 且 $\widetilde u'\in N_C(v)$。例如 $u'\in N_C(v)$，由 $\langle u',v-\widetilde v\rangle=0$，对任何 $z\in C$ 有 $\langle u',z-\widetilde v\rangle=\langle u',z-v\rangle\le0$。

还需要一个关于可微路径的简单事实。若 $w(t)\in C$ 且在区间内部的 $t$ 可微，那么对每个 $n\in N_C(w(t))$ 都有 $\langle n,w'(t)\rangle=0$。这是因为法锥不等式对 $w(t+h)$ 的正、负 $h$ 都成立，分别除以正负 $h$ 后取极限便得到相反的不等式。该事实不要求边界光滑。

在所有路径可微且法锥关系成立的共同满测集上，应用该事实于 $w=v,\widetilde v$ 和交叉法锥元素 $u',\widetilde u'$，有

$$
\langle u',v'-\widetilde v'\rangle
=\langle\widetilde u',v'-\widetilde v'\rangle=0 .
$$

而 $v'-\widetilde v'=-(u'-\widetilde u')$，相减得 $\|u'-\widetilde u'\|^2=0$。所以得到等距刚性：

$$
\boxed{\|v(a)-\widetilde v(a)\|=\|v(b)-\widetilde v(b)\|
\ \Longrightarrow\ v-\widetilde v\ \text{在 }[a,b]\text{ 为常向量},
\quad u'=\widetilde u'\ \text{a.e.}}
$$

反向当然成立。注意这不是说恒定距离就必须等于零；它只强迫沿时间的相对位移完全不变。证明中的法锥与路径正交部分同样适用于有强导数的 Hilbert 空间绝对连续路径；以下逐圈紧性论证则使用有限维。

## 167.2 周期映射具有严格的相对下降性

令 $r$ 为 $T$ 周期输入，在任何有限时段绝对连续。定义一圈映射

$$
\mathcal P:C\to C,\qquad \mathcal P(v_0)=v(T;v_0).
$$

它由初值非扩张性而连续。Brouwer 不动点定理（有限维紧凸集版本，作为已有拓扑定理使用）保证至少一个不动点 $z$，对应周期 stop 解 $v_p$。这也给周期 play 解 $u_p=r-v_p$，因为输入周期且演化唯一。

对任意 $x\in C$，非扩张性给 $\|\mathcal P x-z\|\le\|x-z\|$。若等号成立，上一节的等距刚性给出

$$
\mathcal P x-z=v(T;x)-v(T;z)
=v(0;x)-v(0;z)=x-z .
$$

故 $\mathcal P x=x$。反过来，若 $x$ 已固定，当然等号成立。于是

$$
\boxed{x\notin\operatorname{Fix}\mathcal P,\ z\in\operatorname{Fix}\mathcal P
\quad\Longrightarrow\quad
\|\mathcal P x-z\|<\|x-z\|.}
$$

这种相对任一不动点严格减小距离的性质常称为 paracontraction（旁收缩）。这里没有给全局统一收缩比，也允许多个不动点。一般的非扩张映射未必有这个性质，例如圆盘上的非平凡旋转保持到圆心的距离，却不固定圆周上的点。

## 167.3 所有初值的逐圈收敛

对任意初始 $x_0\in C$，令 $x_k=\mathcal P^k x_0$。固定任一不动点 $z$，序列 $\|x_k-z\|$ 非增故有极限。由于 $C$ 紧，存在子列 $x_{k_j}\to x_\infty\in C$，连续性给 $x_{k_j+1}\to\mathcal P x_\infty$。两个相邻子列的到 $z$ 距离有相同极限，所以

$$
\|\mathcal P x_\infty-z\|=\|x_\infty-z\|.
$$

由上一节 $x_\infty$ 自身是不动点。再以 $x_\infty$ 为参考，$\|x_k-x_\infty\|$ 非增且有趋于零的子列，必全序列趋零。故给定任意初值，存在一个可能依赖于初值的周期解 $v_\infty$，满足

$$
\sup_{0\le t\le T}\|v(kT+t;x_0)-v_\infty(t)\|
\le\|x_k-x_\infty\|\longrightarrow0 .
$$

不等式来自每圈同输入的初值非扩张性和周期时间平移。play 状态差与 stop 状态差的范数相等，因此也一致收敛。有限维紧性在从有界序列提取强收敛子列时至关重要；本章不由此宣称一般无限维情形的强收敛。

## 167.4 所有周期解有共同速度：初始偏移的精确集合

选定一个周期解 $(u_p,v_p)$。另一周期解与它的 stop 距离在 $0,T$ 相等，故由等距刚性存在常向量 $c$ 使

$$
v_q(t)=v_p(t)+c,\qquad u_q(t)=u_p(t)-c .
$$

第1节中的零法锥配对进一步给 $\langle u_p'(t),c\rangle=0$ 几乎处处。反过来，若 $c$ 满足

$$
v_p(t)+c\in C\quad(0\le t\le T),\qquad
\langle u_p'(t),c\rangle=0\quad\text{a.e.},
$$

则 $u_p'\in N_C(v_p+c)$，因为平移后法锥配对不变，故 $(u_p-c,v_p+c)$ 是周期解。于是全部周期 stop 初值精确为

$$
\operatorname{Fix}\mathcal P=v_p(0)+M_p,\qquad
M_p=\bigcap_{t\in[0,T]}(C-v_p(t))
\ \cap\{c:\langle u_p',c\rangle=0\text{ a.e.}\}.
$$

$M_p$ 是闭凸且有界，包含零；特别地，不动点集是非空紧凸。用这个公式就可以辨别哪一些状态分量会在周期激励中消除，哪一些分量永远留下。

若弹性交集 $D_*=\bigcap_t(r(t)-C)$ 非空，取 $u_p$ 为其中任意常向量 $b$，其速度为零。其他周期解的 play 速度也为零，因此所有周期解恰为 $u\equiv a$、$a\in D_*$。如果 $D_*$ 空，所有周期解都有非零塑性路径长度，但不一定唯一；下一节给出一个反例。

用第163章周期功等式，

$$
W_p=\int_0^T\langle v_p,r'\rangle\,dt
=\int_0^T\sigma_C(u_p')\,dt .
$$

右端只依赖共同 play 速度，所以所有周期解的路径长度与周期输入功完全相同。任意初值的每圈功也收敛到该共同值，因为第3节整圈 stop 一致收敛，且 $\int_0^T\|r'\|dt<\infty$。记忆可能影响位置，而未必影响长期每圈耗散。

## 167.5 带平面棱角的塑性记忆反例

在二维取 $C=[-a,a]\times[-b,b]$，其中 $a,b>0$，输入 $r(t)=(w(t),0)$。令 $w$ 在 $[0,1]$ 线性从 $0$ 增至 $L>2a$，在 $[1,2]$ 线性降回 $0$，再以 $T=2$ 周期延拓。因为第一坐标的输入幅度超过 $2a$，弹性交集为空。

法锥为区间法锥的直积。对上升半圈，第一坐标 stop 初值 $v_1(0)=q\in[-a,a]$，其解为 $\min(a,q+w(t))$，终点为 $a$。对下降半圈解为 $\max(-a,a+w(t)-L)$，终点为 $-a$。第二坐标输入恒定，任何初始 $v_2(0)=z\in[-b,b]$ 对应恒定 $v_2=z$、$u_2=-z$，由唯一性知整个演化如此。因此

$$
\mathcal P(q,z)=(-a,z),\qquad
\operatorname{Fix}\mathcal P=\{-a\}\times[-b,b].
$$

一圈就消除第一分量记忆，同时精确保留第二分量。周期解第一半圈的 play 变化量为 $L-2a$，第二半圈为 $-(L-2a)$，所以每圈总变差为 $2(L-2a)$。又有 $\sigma_C(u')=a|u_1'|+b|u_2'|=a|u_1'|$，故每圈功为 $2a(L-2a)$，与 $z$ 无关。

这说明球形屈服集的“交集空即唯一塑性响应”不能直接推广到一般凸集；下一章将从屈服集的严格凸性找回唯一性，再从定量凸性找回收敛速度。

## 习题

<div data-mb-exercise="ch167-ex01">

严格证明凸集内可微路径的切向正交事实；利用两个法锥的不等式和等距条件推导交叉法锥及速度唯一性。

</div>

<div data-mb-exercise="ch167-ex02">

证明一圈映射相对于每个不动点的严格距离下降性质；说明为什么不需要一圈映射是 Banach 收缩。

</div>

<div data-mb-exercise="ch167-ex03">

给出任意初值逐圈强收敛及整圈一致收敛的完整证明，辨别有限维紧性在哪一步使用。

</div>

<div data-mb-exercise="ch167-ex04">

证明周期偏移集合的充分与必要条件及其凸性。证明弹性交集非空时所有周期解都弹性，并证明每圈功的长期极限与初值无关。

</div>

<div data-mb-exercise="ch167-ex05">

计算矩形屈服集在三角周期加载下的周期映射、不动点集、塑性总变差与周期功，明确它反驳了哪项球形结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十七章)
