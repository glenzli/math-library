# 第五十六章　Bredon 同调与轨道范畴上的平衡张量

前几章集中讨论逆变轨道系数系统与 Bredon 上同调。与普通同调和普通上同调的对偶方向类似，也可以让固定空间的逆变链函子与协变系数系统配对，由平衡张量取代自然变换。这个构造不是在每个固定空间分别算同调后求和，而是先通过轨道箭头的相容关系识别链上的系数。本章给出平衡张量的具体生成元与关系、协变系数下的胞腔计算式，并证明这一同调继承前面建立的自然链同伦、细分不变性与等变同伦不变性。

## 56.1　协变系数与平衡张量

记 $U:\mathcal O_G^{\mathrm{op}}\to\mathbf{Ab}$ 为逆变系数系统，$N:\mathcal O_G\to\mathbf{Ab}$ 为协变系数系统。对于轨道箭头 $u:o\to p$，二者分别给 $U(u):U(p)\to U(o)$、$N(u):N(o)\to N(p)$。

**定义 56.1（轨道范畴平衡张量）。** 定义
$$
U\otimes_{\mathcal O_G}N
=\left(\bigoplus_o U(o)\otimes_{\mathbb Z}N(o)\right)/D,
\tag{56.1}
$$
其中 $D$ 由所有如下元素生成：
$$
U(u)x\otimes y-x\otimes N(u)y,
\qquad x\in U(p),\quad y\in N(o),\quad u:o\to p.
\tag{56.2}
$$
第一项在对象 $o$ 的张量分量，第二项在对象 $p$ 的张量分量。公式把同一轨道箭头在两个变量上的对向作用识别。

自然变换 $U\to U'$、$N\to N'$ 分别在张量的对应变量上定义同态，且因自然性保持 (56.2)，故可下降到商群。这与普通张量积在单一对象范畴的情况一致，而一般的轨道范畴还记录不同稳定子之间的系数传递。

## 56.2　可表系统的张量读数

由第五十二章，逆变可表系统记为
$$
R_K(G/H)=\mathbb Z[\operatorname{Hom}(G/H,G/K)].
$$

**命题 56.2（可表系统的平衡张量）。** 对任意协变系数系统 $N$，有自然同构
$$
R_K\otimes_{\mathcal O_G}N\cong N(G/K).
\tag{56.3}
$$

**证明。** 对对象 $o$ 中的基箭头 $v:o\to G/K$ 与 $y\in N(o)$，令 $[v]\otimes y\mapsto N(v)y$。若 $u:o'\to o$，逆变可表的作用将 $[v]$ 变为 $[v\circ u]$，协变性给 $N(v\circ u)y=N(v)N(u)y$，所以映射保持关系 (56.2)，下降为同态。反向将 $z\in N(G/K)$ 送到 $[\operatorname{id}]\otimes z$。根据 (56.2) 取 $u=v$ 和 $x=[\operatorname{id}]$，有
$$
[v]\otimes y=[\operatorname{id}]\otimes N(v)y
$$
在平衡张量中成立，故两映射互逆。各构造与自然变换相容，证明自然性。证毕。

平衡张量对逆变系数系统的直和保持直和：逐对象的普通张量积先分配到各直和项，(56.2) 在每个项内分别施加，取得的商同样直接分解。故若 $U=\bigoplus_i R_{K_i}$，用上式可直接读出 $U\otimes_{\mathcal O_G}N\cong\bigoplus_i N(G/K_i)$。

## 56.3　Bredon 链复形

**定义 56.3（协变系数 Bredon 同调）。** 设 $X$ 为有限无反转 $G$-单纯复形，取固定空间的整数链系数系统 $\underline C_q(X)$。定义
$$
C_q^G(X;N)=\underline C_q(X)\otimes_{\mathcal O_G}N,\qquad
\partial_G=\partial\otimes\operatorname{id},
\tag{56.4}
$$
其同调记为 $H_q^G(X;N)$。自然边界与群限制交换，故微分良定义且平方为零。

**命题 56.4（按轨道的同调链）。** 每个 $q$ 次轨道单纯形的代表 $\sigma$ 选择定向，记其稳定子为 $K_\sigma$，则
$$
C_q^G(X;N)\cong
\bigoplus_{\sigma\in G\backslash X_q}N(G/K_\sigma).
\tag{56.5}
$$
对代表 $\sigma$ 的定向边界，若一个定向面是代表 $\tau$ 的群平移 $g\tau$，则微分将该项系数从 $N(G/K_\sigma)$ 经协变箭头 $G/K_\sigma\to G/K_\tau$ 送到 $N(G/K_\tau)$，乘原边界项的定向符号。

**证明。** 第五十二章公式 (52.8) 已将固定链系数系统表示成每个轨道单纯形的可表系数系统直和。命题 56.2 与直和保持性得到 (56.5)。对于边界的某个面 $g\tau$，稳定子 $K_\sigma$ 逐点固定代表 $\sigma$，所以也固定其面 $g\tau$，即 $g^{-1}K_\sigma g\le K_\tau$。这给轨道箭头发送单位陪集到 $gK_\tau$。在固定链函子上，边界面对应可表系数间沿该箭头的映射，再乘定向符号；对平衡张量施用 (56.3)，该分量就成为 $N$ 的协变箭头作用。因此组合公式与原自然边界一致。证毕。

**例 56.5（反射圆周）。** 若二阶群反射圆周，有两个固定零胞腔 $a,b$ 与一个自由边轨道。记自由轨道系数为 $N_1$、全固定轨道系数为 $N_G$，唯一从自由轨道到固定轨道的协变箭头给 $\theta:N_1\to N_G$。按从 $a$ 到 $b$ 的代表边定向，
$$
C_1^G=N_1,\quad C_0^G=N_G\oplus N_G,\quad
\partial(z)=(-\theta(z),\theta(z)).
$$
故一次同调为 $\ker\theta$，零次同调为 $(N_G\oplus N_G)/\{(-\theta(z),\theta(z)):z\in N_1\}$。这是同一个空间在协变系数方向的计算，与第二十章的逆变上链限制方向相反。

## 56.4　等变同伦与细分

**定理 56.6（同调的等变同伦不变性）。** 对有限无反转 $G$-复形，Bredon 同调满足重心细分不变性。对连续等变映射，可以得到与复合一致的自然诱导同调同态，而且等变同伦的映射诱导同一同态。

**证明。** 自然链映射 $a:\underline C_*(X)\to\underline C_*(Y)$ 与自然链同伦 $D$ 均可与 $N$ 作平衡张量，因为自然性保持 (56.2)。若 $\partial D+D\partial=b-a$，张量后仍有
$$
\partial_G(D\otimes1)+(D\otimes1)\partial_G
=(b-a)\otimes1.
\tag{56.6}
$$
第五十三章已证明相邻单纯映射的棱柱链同伦以及细分与载体选择之间的相互逆链同伦在固定链函子上自然，故它们经 (56.6) 给 Bredon 同调上的同一同态与细分同构。具体地，对连续等变映射 $f:|X|\to|Y|$，取源细分 $X_r$ 上的等变单纯模型 $s:X_r\to Y$，定义
$$
f_*=s_*\circ(S_{r,X})_*.
\tag{56.7}
$$
同一连续同伦类的两模型经共同细分后有有限相邻链（第四十九章）；必要时再细分一次取得源的群相容次序。每段棱柱给同一同态，且细分比较在同调中互为逆，故 (56.7) 与模型选择无关。对另一个映射 $g:|Y|\to |Z|$，取模型 $t:Y_j\to Z$ 后再取 $s:X_r\to Y_j$；用载体映射 $\ell:Y_j\to Y$ 比较原来的 $f$，则
$$
g_*f_*=
t_*(S_{j,Y})_*\ell_*s_*(S_{r,X})_*
=(ts)_*(S_{r,X})_*=(gf)_*.
$$
中间两个比较同态互为逆，且 $ts$ 同伦于 $gf$。恒等映射直接取得恒等。故得同伦不变的协变同调同态。证毕。

**推论 56.7（常值协变系数的轨道商）。** 若 $N$ 为常值系数系统 $A$ 且各箭头均恒等，则
$$
H_q^G(X;N)\cong H_q(X/G;A).
\tag{56.8}
$$

**证明。** 可对 $X$ 再作重心细分，使轨道商具有第三十四章构造的有限单纯剖分。该剖分每个定向单纯形轨道在商中对应一个定向单纯形，轨道边界系数正是按商单纯形的定向符号计数。常值系数时 (56.5) 给每个轨道一个 $A$，所有协变箭头均为恒等，所以其边界和商剖分普通链群完全一致，得到同调同构。由于定理 56.6 细分不变，此结论返回原复形。证毕。

## 习题

<div data-mb-exercise="ch56-ex01" data-mb-answer="ch56-ex01-answer">

**习题 56.1。** 在命题 56.2 的平衡张量中，证明 $[v]\otimes y$ 和 $[\operatorname{id}_{G/K}]\otimes N(v)y$ 是同一个元素，并核对它们各自所在的对象分量。

</div>

<div data-mb-exercise="ch56-ex02" data-mb-answer="ch56-ex02-answer">

**习题 56.2。** 若 $\underline C_q(X)\cong R_H\oplus R_H\oplus R_K$，且 $N(G/H)=\mathbb Z$、$N(G/K)=\mathbb Z/3$，求 $q$ 次 Bredon 链群。

</div>

<div data-mb-exercise="ch56-ex03" data-mb-answer="ch56-ex03-answer">

**习题 56.3。** 在例 56.5 中取 $N_1=N_G=\mathbb Z$、$\theta$ 为乘 $k$ 的映射（$k\ne0$），求全部次数 Bredon 同调。

</div>

<div data-mb-exercise="ch56-ex04" data-mb-answer="ch56-ex04-answer">

**习题 56.4。** 对连续等变同伦等价 $f:X\to Y$，证明 $f_*$ 对每个协变系数系统均为同构。

</div>

<div data-mb-exercise="ch56-ex05" data-mb-answer="ch56-ex05-answer">

**习题 56.5。** 若 $X$ 本身只含一个全群固定点，用 (56.5) 计算任意协变系数的 Bredon 同调，并说明它不是一般的 Borel 同调。

</div>

[查看本章题解](SOLUTIONS.md#第五十六章)
