# 第一百六十七章 一般凸屈服集的周期 Play：等距刚性、逐圈收敛与剩余记忆

球形屈服集的法锥满足加强型距离估计。对于一般紧凸屈服集，周期演化亦具有强于非扩张性的结构：两轨道在一段时间内的距离保持不变时，其 play 速度几乎处处相同。本章由此建立有限维周期映射的逐周期收敛性，并刻画不同周期解之间可能保留的常向量偏移。

## 167.1 任意凸集上的等距刚性

设 $H=\mathbb R^d$，$C\subset H$ 非空紧凸，$0\in C$，输入 $r$ 在有限时段上绝对连续。由第163章的存在唯一性定理，每个 $v_0\in C$ 对应唯一的绝对连续 stop 状态 $v$ 和 play 状态 $u=r-v$，满足

$$
v(t)\in C,\qquad u'(t)\in N_C(v(t))\quad\text{a.e.}
$$

记 $(\widetilde u,\widetilde v)$ 为同一输入的另一解。应用两法锥不等式得

$$
\tfrac12(\|v-\widetilde v\|^2)'
=-\langle u',v-\widetilde v\rangle
-\langle\widetilde u',\widetilde v-v\rangle\le0 .
$$

故距离单调非增。考虑时间区间 $[a,b]$，且假设区间两端的距离相等，则整区间上的距离恒定。上式两内积项各自非负，因而几乎处处

$$
\langle u',v-\widetilde v\rangle
=\langle\widetilde u',\widetilde v-v\rangle=0.
$$

这蕴含交叉法锥关系：$u'\in N_C(\widetilde v)$ 且 $\widetilde u'\in N_C(v)$。事实上 $u'\in N_C(v)$，由 $\langle u',v-\widetilde v\rangle=0$，对任何 $z\in C$ 有 $\langle u',z-\widetilde v\rangle=\langle u',z-v\rangle\le0$。

下面证明可微路径的切向正交性质。若 $w(t)\in C$ 且在区间内点 $t$ 可微，那么对每个 $n\in N_C(w(t))$ 都有 $\langle n,w'(t)\rangle=0$。这是因为法锥不等式对 $w(t+h)$ 的正、负 $h$ 都成立，分别除以 $h$ 后取极限得到方向相反的两个不等式。该事实不依赖于边界光滑性。

在所有路径可微且法锥关系成立的共同满测集上，应用该事实于 $w=v,\widetilde v$ 和交叉法锥元素 $u',\widetilde u'$，有

$$
\langle u',v'-\widetilde v'\rangle
=\langle\widetilde u',v'-\widetilde v'\rangle=0 .
$$

而 $v'-\widetilde v'=-(u'-\widetilde u')$，将两个等式相减得 $\|u'-\widetilde u'\|^2=0$。由此得到等距刚性结论：

$$
\boxed{\|v(a)-\widetilde v(a)\|=\|v(b)-\widetilde v(b)\|
\ \Longrightarrow\ v-\widetilde v\ \text{在 }[a,b]\text{ 为常向量},
\quad u'=\widetilde u'\ \text{a.e.}}
$$

反向蕴含式亦成立。该刚性结论并不要求两轨道距离为零，而是表明它们的相对位移在时间上为常向量。证明中的法锥配对及切向正交性质亦适用于一般 Hilbert 空间中的绝对连续路径；以下逐周期收敛的紧性论证则依赖有限维假设。

## 167.2 周期映射具有严格的相对下降性

令 $r$ 为 $T$ 周期输入，在任意有限时间区间上绝对连续。定义周期映射

$$
\mathcal P:C\to C,\qquad \mathcal P(v_0)=v(T;v_0).
$$

由初值非扩张性，该映射连续。Brouwer 不动点定理（有限维紧凸集版本，作为外部拓扑定理使用）保证存在至少一个不动点 $z$，对应周期 stop 解 $v_p$。相应得到周期 play 解 $u_p=r-v_p$，其周期性来自输入周期性及演化唯一性。

对任意 $x\in C$，由非扩张性得 $\|\mathcal P x-z\|\le\|x-z\|$。如果等号成立，上一节的等距刚性给出

$$
\mathcal P x-z=v(T;x)-v(T;z)
=v(0;x)-v(0;z)=x-z .
$$

故 $\mathcal P x=x$。反之，若 $x$ 已固定，等号显然成立。于是

$$
\boxed{x\notin\operatorname{Fix}\mathcal P,\ z\in\operatorname{Fix}\mathcal P
\quad\Longrightarrow\quad
\|\mathcal P x-z\|<\|x-z\|.}
$$

这种相对于任一不动点严格减小距离的性质常称为 paracontraction（旁收缩）。这一性质不要求存在统一的严格收缩因子，且允许多个不动点。一般非扩张映射未必具有该性质，例如圆盘上的非平凡旋转保持到圆心的距离，却不固定圆周上的点。

## 167.3 所有初值的逐圈收敛

对任意初值 $x_0\in C$，令 $x_k=\mathcal P^k x_0$。固定任一不动点 $z$，序列 $\|x_k-z\|$ 单调非增，故极限存在。由 $C$ 紧，存在子列 $x_{k_j}\to x_\infty\in C$，映射连续性给出 $x_{k_j+1}\to\mathcal P x_\infty$。上述两个子列到 $z$ 的距离趋于同一极限，所以

$$
\|\mathcal P x_\infty-z\|=\|x_\infty-z\|.
$$

由上一节的严格下降性质知 $x_\infty$ 为不动点。再以 $x_\infty$ 为比较不动点，$\|x_k-x_\infty\|$ 非增且有趋于零的子列，故整个序列趋零。因此任意可行初值均对应一个极限周期解（可能依赖该初值） $v_\infty$，满足

$$
\sup_{0\le t\le T}\|v(kT+t;x_0)-v_\infty(t)\|
\le\|x_k-x_\infty\|\longrightarrow0 .
$$

不等式由输入周期性和各周期内的初值非扩张性得到。play 状态差与 stop 状态差的范数相等，因此亦一致收敛。有限维紧性在从有界序列提取强收敛子列时是上述证明的关键；该紧性论证不能直接推广至一般无限维空间。

## 167.4 所有周期解有共同速度：初始偏移的精确集合

选定一个周期解 $(u_p,v_p)$。任一其他周期解与参考周期解的 stop 距离在 $0,T$ 相等，故由等距刚性存在常向量 $c$ 使

$$
v_q(t)=v_p(t)+c,\qquad u_q(t)=u_p(t)-c .
$$

第1节中的法锥配对为零的条件进一步蕴含 $\langle u_p'(t),c\rangle=0$ 几乎处处。反之，若 $c$ 满足

$$
v_p(t)+c\in C\quad(0\le t\le T),\qquad
\langle u_p'(t),c\rangle=0\quad\text{a.e.},
$$

则 $u_p'\in N_C(v_p+c)$，由平移后的法锥配对保持不变，故 $(u_p-c,v_p+c)$ 是周期解。于是全部周期 stop 的初值集合为

$$
\operatorname{Fix}\mathcal P=v_p(0)+M_p,\qquad
M_p=\bigcap_{t\in[0,T]}(C-v_p(t))
\ \cap\{c:\langle u_p',c\rangle=0\text{ a.e.}\}.
$$

$M_p$ 是闭凸且有界，包含零；特别地，不动点集是非空紧凸。用这个公式就可以辨别哪一些状态分量会在周期激励中消除，哪一些分量永远留下。

若弹性交集 $D_*=\bigcap_t(r(t)-C)$ 非空，取 $u_p$ 为其中任意常向量 $b$，其速度为零。其他周期解的 play 速度亦为零，因此所有周期解恰为 $u\equiv a$、$a\in D_*$。如果 $D_*$ 空，每个周期解的塑性路径长度均为正，但周期解未必唯一；下一节给出一个反例。

由第163章的周期能量恒等式，

$$
W_p=\int_0^T\langle v_p,r'\rangle\,dt
=\int_0^T\sigma_C(u_p')\,dt .
$$

右端仅依赖共同的 play 速度，故所有周期解的路径长度与周期输入功完全相同。任意初值对应的每周期输入功亦收敛至该共同值，因为第3节整圈 stop 一致收敛，且 $\int_0^T\|r'\|dt<\infty$。记忆可能影响位置，但不影响长期每圈耗散。

## 167.5 带平面棱角的塑性记忆反例

在二维取 $C=[-a,a]\times[-b,b]$，其中 $a,b>0$，输入 $r(t)=(w(t),0)$。令 $w$ 在 $[0,1]$ 线性从 $0$ 增至 $L>2a$，在 $[1,2]$ 线性降回 $0$，再按 $T=2$ 周期进行延拓。由于第一坐标的输入幅度超过 $2a$，弹性交集为空。

矩形的法锥等于两坐标区间法锥的直积。在非减的前半周期，设第一坐标 stop 初值 $v_1(0)=q\in[-a,a]$，其解为 $\min(a,q+w(t))$，终点为 $a$。在非增的后半周期，解为 $\max(-a,a+w(t)-L)$，终点为 $-a$。第二个输入坐标恒定，任意初始值 $v_2(0)=z\in[-b,b]$ 对应恒定 $v_2=z$、$u_2=-z$，由唯一性知此坐标在演化中不变。因此

$$
\mathcal P(q,z)=(-a,z),\qquad
\operatorname{Fix}\mathcal P=\{-a\}\times[-b,b].
$$

一个周期后第一坐标的初值依赖消失，而第二坐标完全保持初值。周期解第一半圈的 play 增量为 $L-2a$，第二半圈为 $-(L-2a)$，所以每周期总变差为 $2(L-2a)$。又有 $\sigma_C(u')=a|u_1'|+b|u_2'|=a|u_1'|$，故每圈功为 $2a(L-2a)$，与 $z$ 无关。

因此球形屈服集的“交集空即唯一塑性响应”不能直接推广至一般凸集；下一章将利用严格凸性建立唯一性，并由定量凸性条件推导收敛速率。

## 习题

<div data-mb-exercise="ch167-ex01">

严格证明凸集内可微路径的切向正交事实；利用两个法锥的不等式和等距条件推导交叉法锥及速度唯一性。

</div>

<div data-mb-exercise="ch167-ex02">

证明周期映射相对于每个不动点的严格距离递减性质；说明该性质无需假设周期映射为 Banach 收缩。

</div>

<div data-mb-exercise="ch167-ex03">

给出任意初值逐周期强收敛及每周期轨道的一致收敛的完整证明，指出有限维紧性在证明中的作用。

</div>

<div data-mb-exercise="ch167-ex04">

证明周期偏移集合的充分与必要条件及其凸性。证明弹性交集非空时所有周期解都弹性，并证明每圈功的长期极限与初值无关。

</div>

<div data-mb-exercise="ch167-ex05">

计算矩形屈服集在三角波周期加载下的周期映射、不动点集、塑性总变差与周期输入功，指出该例表明哪项球形屈服集结论不可直接推广。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十七章)
