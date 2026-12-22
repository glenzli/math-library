# 第四章　极大单调与 Minty 满射定理

第二章在零点处给阶跃函数补了一段竖线。能更新的旧点就从带缺口的集合变成了整条数轴。到了 Hilbert 空间，没有“竖线中间还有哪些值”这样直接的判断。怎样知道一张单调图被补满以后，$x=y+\lambda a$ 真能取遍整个空间？

把同一对 $(y,a)$ 改写成 $x=y+\lambda a$ 与 $v=y-\lambda a$，原先关于内积的约束就变成了 $\|v-v'\|\le\|x-x'\|$。于是，若仍缺一个旧点 $x$，问题变成：能否在 $x$ 处为一个部分定义的非扩张映射添一个值？

## 4.1 最近点与一个平方距离不等式

本章一直在实 Hilbert 空间 $H$ 中工作。单调和预解算子的含义见定义 2.2、2.4；极大单调是指图不能被另一张单调图真包含，不是说某处的算子值“最大”。

**引理 4.1（闭凸集上的投影）。** 设 $C\subseteq H$ 非空、闭且凸。对每个 $u\in H$，存在唯一的 $p=P_Cu\in C$ 最小化 $\|u-p\|$。它由下列条件刻画：
$$
p\in C,\qquad
\langle u-p,z-p\rangle\le0\quad(z\in C).
$$
特别地，对任意 $z\in C$，
$$
\|z-p\|^2\le\|z-u\|^2-\|p-u\|^2.
$$

**证明。** 令 $d=\inf_{z\in C}\|z-u\|$，选 $p_n\in C$ 使 $\|p_n-u\|\to d$。因为中点留在 $C$ 中，平行四边形恒等式给出
$$
\|p_n-p_m\|^2
=2\|p_n-u\|^2+2\|p_m-u\|^2
 -4\left\|\frac{p_n+p_m}{2}-u\right\|^2
\le2\|p_n-u\|^2+2\|p_m-u\|^2-4d^2.
$$
所以 $(p_n)$ 是 Cauchy 列，在 $H$ 中收敛到 $C$ 内的一点 $p$，并且 $\|p-u\|=d$。同一估计用在两个最小点上，给出唯一性。对 $z\in C$、$0<t\le1$，点 $p+t(z-p)$ 仍在 $C$，故
$$
-2t\langle u-p,z-p\rangle+t^2\|z-p\|^2\ge0.
$$
除以 $t$、令 $t\downarrow0$ 即得内积条件。反过来，从
$$
\|z-u\|^2=\|p-u\|^2+\|z-p\|^2-2\langle u-p,z-p\rangle
$$
既得最优性，也得最后的平方距离估计。

## 4.2 怎样为非扩张映射添一个值

**引理 4.2（非扩张映射的单点延拓）。** 设 $D\subseteq H$，且 $R:D\to H$ 满足 $\|Rx-Rx'\|\le\|x-x'\|$ 对一切 $x,x'\in D$ 成立。给定 $x_0\in H\setminus D$，存在 $v_0\in H$，使得把 $x_0$ 的像指定为 $v_0$ 后，所得映射在 $D\cup\{x_0\}$ 上仍非扩张。

**证明。** 若 $D=\varnothing$，任取 $v_0$ 即可。否则，对每个 $a\in D$，记 $b_a=Ra$、$r_a=\|a-x_0\|$。可行的 $v_0$ 就是同时落在所有闭球 $B_a=\{v:\|v-b_a\|\le r_a\}$ 内的点。

先取有限非空的 $F\subseteq D$。函数
$$
\Phi(v)=\max_{a\in F}\{\|v-b_a\|^2-r_a^2\}
$$
取到最小值：只需在有限维子空间 $\operatorname{span}\{b_a:a\in F\}$ 内找，正交投影到其中不会增大任何一项，而在该子空间里 $\Phi$ 连续且在无穷远处趋于 $+\infty$。设 $v_\star$ 为一个最小点，把在 $v_\star$ 处达到最大值的指标组成 $F_\star$。则 $v_\star$ 属于中心 $\{b_a:a\in F_\star\}$ 的凸包。

为证这一点，设 $p$ 是 $v_\star$ 到这个凸包的投影；有限个点的凸包是紧集，因为它是有限维闭系数单纯形的连续像，故可以使用引理 4.1。若 $p\ne v_\star$，则对每个 $a\in F_\star$，
$$
\langle v_\star-b_a,p-v_\star\rangle
=-\|v_\star-p\|^2+\langle v_\star-p,b_a-p\rangle
\le-\|v_\star-p\|^2<0.
$$
因此朝 $p$ 移一小步时，每个原来达到最大值的平方项严格下降。其余项原先严格小于最大值，且只有有限项，取足够小的同一步仍严格小于原最大值。这与 $v_\star$ 的最优性矛盾。

于是可取非负系数 $\theta_a$（$a\in F_\star$），使 $\sum_a\theta_a=1$ 且 $v_\star=\sum_a\theta_a b_a$。记 $\bar a=\sum_a\theta_a a$，以下和式只对 $F_\star$ 求和。对任意向量组 $(w_a)$ 及其加权平均 $\bar w=\sum_a\theta_a w_a$，展开平方可得
$$
\sum_a\theta_a\|w_a-\bar w\|^2
=\sum_a\theta_a\|w_a\|^2-\|\bar w\|^2
=\frac12\sum_{a,b}\theta_a\theta_b\|w_a-w_b\|^2.
$$
用 $R$ 的非扩张性比较两组向量，便有
$$
\begin{aligned}
\Phi(v_\star)
&=\sum_a\theta_a(\|v_\star-b_a\|^2-\|a-x_0\|^2)\\
&\le\frac12\sum_{a,b}\theta_a\theta_b\|a-b\|^2
       -\sum_a\theta_a\|a-x_0\|^2\\
&=-\|\bar a-x_0\|^2\le0.
\end{aligned}
$$
这证明任意有限个球的交都非空。

最后，不能因为这些球有界，就把无限维 Hilbert 空间的闭球当作范数紧集。固定一个 $a_*\in D$，对每个含 $a_*$ 的有限子集 $F$，令 $K_F=\bigcap_{a\in F}B_a$，$p_F=P_{K_F}0$。这些交集闭凸非空且包含在 $B_{a_*}$ 中，故
$$
s=\sup_{F\ni a_*}\|p_F\|^2<\infty,
$$
其中上确界只对有限 $F$ 取。可以选择递增的有限集 $F_n$ 使 $\|p_{F_n}\|^2\to s$：先选逼近上确界的各个有限集，再取逐次并集；加上更多约束不会降低最小距离。若 $m\ge n$，则 $p_{F_m}\in K_{F_n}$，引理 4.1 给出
$$
\|p_{F_m}-p_{F_n}\|^2\le s-\|p_{F_n}\|^2.
$$
故 $p_{F_n}$ 收敛到某个 $v_0\in H$。对任意 $a\in D$，点 $p_{F_n\cup\{a\}}$ 位于 $B_a$，由同一估计与 $p_{F_n}$ 的距离也趋于零。$B_a$ 闭，所以 $v_0\in B_a$。这就给出了所需的像。

## 4.3 把延拓译回单调图

**定理 4.3（Minty 满射与预解算子对应）。** 设 $A:H\rightrightarrows H$ 单调，则以下条件等价：

1. $A$ 极大单调。
2. 对每个 $\lambda>0$，$\operatorname{ran}(I+\lambda A)=H$。
3. 对某个 $\lambda>0$，$\operatorname{ran}(I+\lambda A)=H$。

此外，固定 $\lambda>0$，$A\mapsto J_{\lambda A}$ 把全体极大单调算子与全空间上全体牢固非扩张映射一一对应。这里的“全空间”指映射的定义域为 $H$，不要求映射本身满射。

**证明。** 对 $\operatorname{gra} A$ 上的点 $(y,a)$ 令
$$
x=y+\lambda a,\qquad v=y-\lambda a.
$$
这组变换可逆，且对任意两对点都有恒等式
$$
\|x-x'\|^2-\|v-v'\|^2=4\lambda\langle y-y',a-a'\rangle.
$$
所以单调性等价于变换所得关系满足 $\|v-v'\|\le\|x-x'\|$。特别地，同一个 $x$ 不可能配不同的 $v$。变换后的关系因此是一个非扩张映射 $R:D_\lambda\to H$ 的图，其中 $D_\lambda=\operatorname{ran}(I+\lambda A)$，并且 $R=2J_{\lambda A}-I$。

若 $A$ 极大单调而某个 $x_0$ 不属于 $D_\lambda$，引理 4.2 可添上一对 $(x_0,v_0)$，仍保持非扩张性。逆变换给出
$$
y_0=(x_0+v_0)/2,\qquad a_0=(x_0-v_0)/(2\lambda).
$$
原恒等式保证添上 $(y_0,a_0)$ 后仍单调，而它不是旧图中的点，矛盾。故 1 推 2，2 推 3 是直接的。如果对于某个 $\lambda$ 已有 $D_\lambda=H$，任何更大的单调图也会变换成单值非扩张映射，且必须在 $H$ 上等于原来的 $R$。所以不能再添点，3 推 1。

最后，命题 2.9 说明 $J_{\lambda A}$ 牢固非扩张。反过来，若 $J:H\to H$ 牢固非扩张，则
$$
\|(2J-I)x-(2J-I)x'\|^2
=\|x-x'\|^2+4\big(\|Jx-Jx'\|^2-\langle Jx-Jx',x-x'\rangle\big)
\le\|x-x'\|^2.
$$
把 $R=2J-I$ 的图作上述逆变换，便得到
$$
\operatorname{gra} A
=\{(Jx,(x-Jx)/\lambda):x\in H\}.
$$
它单调且 $D_\lambda=H$，所以极大单调，预解算子正是 $J$。逆变换公式同时给出唯一性。

这就补上了第二章经典输入 2.7 的证明。极大性保证的是任意旧点都能做隐式更新，并不保证存在不动点。例如例 2.12 的常值算子处处可更新，故本身已极大单调，但它没有零点。

## 4.4 法锥让投影成为隐式更新

假设 $C\subseteq H$ 是一个非空闭凸集。点 $y\in C$ 可选的箭头，不必限制在从 $y$ 指向集合内部的方向。恰好相反，投影点到旧点的连线应指向集合外侧；从它往集合内任意一点走，内积都不会为正。

**定义 4.4（法锥算子）。** 令
$$
N_C(y)=
\begin{cases}
\{a\in H:\langle a,z-y\rangle\le0\text{ 对所有 }z\in C\},&y\in C,\\
\varnothing,&y\notin C.
\end{cases}
$$

**命题 4.5（投影是法锥的预解算子）。** 对任意非空闭凸集 $C\subseteq H$，$N_C$ 极大单调，零点集恰为 $C$，且 $J_{\lambda N_C}=P_C$ 对每个 $\lambda>0$ 都成立。

**证明。** 若 $a\in N_C(y)$、$b\in N_C(z)$，则 $\langle a,z-y\rangle\le0$、$\langle b,y-z\rangle\le0$；相加便得 $\langle y-z,a-b\rangle\ge0$。若 $x\in H$，取 $p=P_Cx$，引理 4.1 给出 $\langle x-p,w-p\rangle\le0$ 对每个 $w\in C$ 成立。所以 $(x-p)/\lambda\in N_C(p)$，即 $x\in p+\lambda N_C(p)$。这证明 $I+\lambda N_C$ 满射，按定理 4.3 可知 $N_C$ 极大单调，且 $p=J_{\lambda N_C}x$。最后，当且仅当 $y\in C$ 时，$N_C(y)$ 含有零向量，故零点集为 $C$。

**例题 4.6（把外部点投回单位球）。** 设 $H$ 非零，$C=\{y\in H:\|y\|\le1\}$。求 $N_C(y)$ 与 $J_{\lambda N_C}x$ 的显式公式。

**解。** 对 $y\in C$，$a\in N_C(y)$ 当且仅当 $\|a\|\le\langle a,y\rangle$，因为 $\langle a,z\rangle$ 在单位球上的最大值为 $\|a\|$（$a\ne0$ 时取 $z=a/\|a\|$）。若 $a\ne0$，Cauchy–Schwarz 说明这必须在 $\|y\|=1$ 时取等，且 $a$ 是 $y$ 的正倍数。反过来，单位向量 $y$ 的任意非负倍数都满足该不等式。因此
$$
N_C(y)=
\begin{cases}
\{0\},&\|y\|<1,\\
\{t y:t\ge0\},&\|y\|=1,\\
\varnothing,&\|y\|>1.
\end{cases}
$$
若 $\|x\|\le1$，取 $y=x$、$a=0$ 即满足 $x=y+\lambda a$。若 $\|x\|>1$，取 $y=x/\|x\|$ 和 $a=(\|x\|-1)y/\lambda$ 也满足同一式子。由命题 2.3 知这是唯一解，故
$$
J_{\lambda N_C}x=P_Cx=\frac{x}{\max\{1,\|x\|\}}.
$$
尽管法锥只定义在 $C$ 上，预解算子的输入却可以是整个 $H$。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1**　设 $A:H\rightrightarrows H$ 单调。证明 $A$ 极大单调当且仅当每个满足 $\langle y-z,a-b\rangle\ge0$ 对一切 $(z,b)\in\operatorname{gra}A$ 成立的 $(y,a)\in H\times H$，都在 $\operatorname{gra}A$ 内。由此证明极大单调图在 $H\times H$ 的范数拓扑下是闭集。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2**　取例 2.5 的单值阶跃图 $S$。证明它有且仅有一个极大单调扩张，并求该扩张的预解算子在 $x=\pm\lambda$ 处的值，其中 $\lambda>0$。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3**　设 $n\in H\setminus\{0\}$、$\eta\in\mathbb R$，令 $C=\{y:\langle n,y\rangle\le\eta\}$。求半空间的法锥 $N_C(y)$ 与预解算子 $J_{\lambda N_C}x$。固定 $z\in C$，确定命题 2.11 中的距离平方估计对哪些 $x$ 取等号。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4**　在实线上令单调图只包含 $(-1,-1)$、$(1,1)$ 两点，取 $\lambda=1$。求该图在定理 4.3 的换元下得到的部分映射。证明它有无穷多个极大单调扩张：具体做法是对每个 $c\in[-2,2]$ 延拓成一个在 $x=0$ 取值 $c$ 的全域非扩张映射，再译回单调图。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5**　设 $A:H\rightrightarrows H$ 极大单调，且有 $\mu>0$ 使任意两对图上的点都满足 $\langle y-z,a-b\rangle\ge\mu\|y-z\|^2$。证明对任意 $\lambda>0$，$J_{\lambda A}$ 的 Lipschitz 常数至多为 $1/(1+\lambda\mu)$。举一个达到此界的算子。

</div>
