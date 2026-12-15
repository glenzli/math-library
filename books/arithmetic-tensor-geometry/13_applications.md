# 第十三章　从张量不等式到数论命题

一个数论证明需要先说明哪种整数、周期或素数数据被写进张量。只有在完成这一步后，
谱值的下界和局部高度的上界才在同一个对象上相遇。本章用 $abc$ 的截断计数展示
如何写出实际的算术输入，再说明周期与素数分布两条应用怎样调用前面建立的比较。
整数例子有一个约定。遇到素数 $p$ 就计一次，无论它出现了多少次。

## 13.1 只数一次的接触

对正整数 $n$，记 $\operatorname{rad}(n)=\prod_{p\mid n}p$。
设 $a,b,c$ 为互素正整数且 $a+b=c$。取 $P=[a:b]$ 和标记二元式
$F(X,Y)=XY(X+Y)$。因为 $(a,b)$ 在每个素数处都至少有一个单位坐标，
$P$ 的模 $p$ 剩余处在 $F$ 的零集合中，恰好当 $p$ 除 $a,b,c$ 至少一个。
因此截断计数为 $\ln\operatorname{rad}(abc)$。这个等式只检查是否接触，
高阶接触不会重复记入右边。

函数域上的对应规律可以完全从求导证明。

**命题 13.1（Mason–Stothers）。** 在特征零域 $F$ 上，设两两互素的非零多项式
$A,B,C\in F[t]$ 满足 $A+B=C$，且至少一个非常数。设 $\operatorname{rad}(ABC)$
为 $ABC$ 的不重复首一不可约因子之积。则

$$
\max(\deg A,\deg B,\deg C)\le \deg\operatorname{rad}(ABC)-1.
$$

**证明。** $W=A'B-AB'$ 非零。否则 $(A/B)'=0$，在特征零的有理函数域中
这意味着 $A/B$ 为常数。互素性继而迫使 $A,B$ 都为常数，与假设矛盾。
在代数闭包中，若 $\alpha$ 是 $A$ 的 $m$ 重根，$W$ 至少在 $\alpha$ 处
消失 $m-1$ 阶。对 $B$ 同样。对 $C$，把 $W$ 改写成 $A'C-AC'$，
得到同样的界。三者的根集不相交，因此 $ABC/\operatorname{rad}(ABC)$
整除 $W$（特征零保证不可约因子可分）。再用
$\deg W\le\deg A+\deg B-1$，即得 $\deg C\le\deg\operatorname{rad}(ABC)-1$。
由等式 $B'C-BC'=-W$ 及 $A'C-AC'=W$ 对另外两个次数重复即可。证毕。

整数上不能照搬这个导数论证。局部高阶接触可在 Witt 向量和一阶提升中读取，
而要把这些读取变成**同一个**全局量，必须处理处与处之间的选择不相容。
即使取两个标量 $2,3$，逐处取最小对数也给
$\ln2-\ln2-\ln3=-\ln3$，尽管两个标量各自的加权和均为零。
该例的无限处取到 $2$，在 $2,3$ 处分别取到各自可被整除的值。要用第四章以后的
不等式，证明还必须提供共同的目标输出，而不能只对这些局部最小值使用乘积公式。

## 13.2 一个有效截断界如何推出整数不等式

**外部输入（移动二元式）。** OpenAI 的 *The abc conjecture* 中的移动二元式定理。
固定整数 $D\ge1,d\ge3$ 及 $\eta>0$。对次数至多 $D$ 的数域 $K$、平方自由
的 $d$ 次二元式 $F$ 以及不在零除子上的 $P\in\mathbb P^1(K)$，有

$$
(d-2-\eta)h(P)\le N_K(F,P)
 +C_{D,d,\eta}(1+h(F)+\delta_K),\qquad
\delta_K=\frac{\ln|\operatorname{disc}K|}{[K:\mathbb Q]} .
$$

$N_K$ 在各有限处分别将 $P$ 的坐标和 $F$ 的系数化为局部原始代表，再对
$\overline F(\overline P)=0$ 的素理想按 $\ln \mathrm N\mathfrak p/[K:\mathbb Q]$
计一次。原稿的有限阻碍定理把坏的截断界编码为若干标签的矩阵输入，在每处
可选一个低范数代表。Witt 证书在所有标签上使这些代表经共同读出后相合，
并在指定标签上得到单位矩阵。对“能读出哪一个标签”的局部收益应用阿代尔
比较，舍入和共同输入的控制负责从证书回到全局高度。这是该结果使用本书理论
的环节，坏数据的构造和有限阻碍的定量校准见应用原稿。
[The abc conjecture](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/paper.pdf)

现在从输入定理完整推出通常的整数 $abc$ 界。取 $K=\mathbb Q,d=3$，
$F=XY(X+Y)$，有 $\delta_K=h(F)=0$。原始坐标的高度为
$h([a:b])=\ln\max(a,b)\ge\ln c-\ln2$。以
$\eta=\varepsilon/(1+\varepsilon)$ 代入，得

$$
\ln c\le (1+\varepsilon)\ln\operatorname{rad}(abc)
 +\ln2+(1+\varepsilon)C_{1,3,\eta}.
$$

指数化即得所需乘数。跨处定义的 $N_K$ 在这里恰为整数组合数中的根基，
所以截断阴影、复嵌入密度和证书预算都已经体现在输入定理的常数里。

原稿的有效整数定理进一步给出显式阈值
$T_\varepsilon=\operatorname{tow}_6(10^{15}(1+\lceil1/\varepsilon\rceil))$，
其中 $\operatorname{tow}_0(x)=x,\ \operatorname{tow}_{j+1}(x)=2^{\operatorname{tow}_j(x)}$。
超过此阈值，$c\le\operatorname{rad}(abc)^{1+\varepsilon}$。给出显式阈值与
给出最优常数是两件事。后者仍能由阈值计算。对给定的有理数 $\varepsilon=p/q>0$，
先用 $\varepsilon/2$ 的阈值。超过它时，

$$
\frac{c}{\operatorname{rad}(abc)^{1+\varepsilon}}
\le c^{-\varepsilon/(2+\varepsilon)}.
$$

以 $(1,1,2)$ 的比值 $2^{-\varepsilon}$ 为基准。若还满足 $c>2^{2+\varepsilon}$，
该上界严格小于基准。故在有限范围内枚举三元组即可找到所有最大点。取 $q$ 次幂后
比较的是准确有理数 $c^q/\operatorname{rad}(abc)^{p+q}$，无需用浮点数判断相等。

## 13.3 周期轨道与指数

第十一章的结论是一个从周期关系到群轨道的接口。为应用于对数与指数，需要选取
相容呈示的体系、算出二进轨道的群，并将其维数与对数的线性独立性相联系。
给出 Schanuel 的最终形式以后，其若干常用推论则是短的域论论证。

**外部输入（复 Schanuel）。** OpenAI《Schanuel’s conjecture》的第一个主结果
给出，对 $\mathbb Q$ 线性独立的 $z_1,\ldots,z_n\in\mathbb C$，

$$
\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z_1,\ldots,z_n,e^{z_1},\ldots,e^{z_n})\ge n .
$$

原稿把 $z$ 写成沿 $u=\exp(tz)$ 从 $1$ 到 $e^z$ 的积分
$\int du/u$，再使用周期关系和算术特化。对 $z_1=1,z_2=i\pi$，
二者线性独立，因为一个是非零实数，另一个
是非零纯虚数。相应指数是 $e,-1$，而添入代数数 $i$ 不改变超越次数，于是
$\mathbb Q(e,\pi)$ 的超越次数至少为 $2$，故 $e,\pi$ 代数独立。
奇 zeta 值和 Leopoldt–Gross–Kuz’min 的应用，分别改用迭代积分的周期张成与
单位的对数、局部范数。在各例中，群的识别或行的线性独立是后续应用需要提供
的输入。
[Schanuel 原稿](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Schanuels-conjecture-December-11-2026/paper.pdf)
· [OpenAI family 382 命题对照](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/382.md)

## 13.4 素数分布与完全幂

扩展黎曼假设原稿把 Dedekind $\zeta_K$ 的零点用于素理想计数的误差项。
其张量步骤所需的接口是一种数字揭示问题。把待揭示的分段数字看成共享指标，
得到独立于所用构造的线长下界。假设存在偏离直线的零点，则由相应的计数偏差
构造出过低的揭示成本。这个推导同时用到解析数论输入和第六、九、十章中
不同层次的比较，其中任何一个位置上的展开秩都不能直接替代平面值。
在 $K=\mathbb Q$ 时，Dedekind zeta 函数的素理想乘积就是通常的
Euler 乘积，所以定理特化为经典黎曼假设。
[扩展黎曼假设原稿及形式化范围](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/384.md)

12 月 14 日关于完全幂的原稿以同时阿代尔比较和射影谱高度为输入研究
$x^i+y^j=z^k$ 与连续强幂数。Beal 命题说正整数解在 $i,j,k\ge3$ 时有共同
素因子。从这个命题推出等指数的 Fermat 命题只需一次约分。若
$x^n+y^n=z^n$，令 $g=\gcd(x,y,z)$，除去 $g^n$ 得到三元最大公因数为一的
正整数解。Beal 的结论给出共同素因子，矛盾。此推论只用了定理的陈述。
得到 Beal 的纸面证明走的是高度比较与整数的局部分类。
[Beal 与强幂数原稿和形式化范围](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md)

读形式化材料时可以分别检查目标等式的量词、证明文件和纸面论证的对应。
Family 382 的核验目标包含多项超越论结论，文档单列了它没有覆盖的一般张量界、
霍奇滤过比较与周期单值化定理。Family 385 中，Beal 的形式化证明使用的是与
论文不同的论证。同一个最终陈述可以有多条证明路径，核验目标的意义要连同
使用的路径一起说明。

## 习题

<div data-mb-exercise="applications-function-field-abc">

**习题 13.1。** 对 $A=t^2,\ B=1-t^2,\ C=1$，计算 $W$ 和根基的次数，
核对命题 13.1。为什么正特征下可以用 $p$ 次幂使这个导数论证失效？

</div>

<div data-mb-exercise="applications-pairwise-coprime">

**习题 13.2。** 设 Beal 命题成立。若 $x^i+y^j=z^k$ 且 $\gcd(x,y)=1$，
对 $i,j,k$ 能说什么？将等指数情形的约分论证用于两两互素的基数。

</div>
