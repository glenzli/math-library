# 第五十三章　一条 Legendrian 纽结怎样变成四维 Stein 二手柄，为什么接触负一手术要减在接触标架上

第十三、十七、十八章通过投影计算 Legendrian 纽结的标架、Thurston–Bennequin 整数及稳定化变化。现在这些整数不再只是区分曲线嵌入的指标：把一个 Legendrian 纽结作为附着圈可以扩充四维 Stein 填充，其边界发生接触手术。关键是接触手术中的“负一”是相对于接触标架而言的，不是相对于普通 Seifert 经线的手术系数。

## 53.1 两种标架与边界斜率

设 $K\subset(S^3,\xi_{\rm std})$ 为有向 Legendrian 纽结，$\mu$ 为其正子午线，$\lambda_S$ 为零链接的首选 Seifert 经线。在边界环面上，任一框架的平行推离类可写成 $\lambda_S+b\mu$；其与原纽结的链接数为 $b$（子午线的链接数取一）。

接触框架在每点取 $\xi$ 内与 Legendrian 切线横向的向量，连续绕圈的推离类就是

$$
 \lambda_c=\lambda_S+tb(K)\mu .
 \tag{53.1}
$$

这里 $tb(K)$ 的定义是接触推离与原结的整数链接数，即第十三章的经典不变量。普通整数 Dehn 手术系数 $b$ 的约定是在填入一个实心环面时令其子午线对应 $\lambda_S+b\mu$。

若在接触框架下进行系数 $-1$ 的手术，新实心环面的子午线为 $\lambda_c-\mu$，于是

$$
 \boxed{\lambda_{\mathrm{fill}}
     =\lambda_S+(tb(K)-1)\mu.}
 \tag{53.2}
$$

相对于 Seifert 框架的普通光滑手术系数正是 $tb(K)-1$，而非恒等于 $-1$。这个算式也说明稳定化使 $tb$ 降一后，第一次手术和稳定化后的手术通常已有不同的底层流形。

## 53.2 Stein 二手柄的附着定理

这里使用标准的四维 Stein/Weinstein 2-手柄附着定理作为明确外部输入：若 $(W,J)$ 是紧 Stein 域，其接触边界为 $(Y,\xi)$，且在 $Y$ 上选定 Legendrian 圈，则可沿其附着一个实四维、指标二的 Stein 手柄，光滑附着框架必须比接触框架少一扭。扩充后的紧 Stein 域的边界接触流形就是该 Legendrian 圈的接触 $(-1)$ 手术。这个结论也常用 Weinstein 手柄模型表述；本章不试图从局部 Morse–Stein 函数重新证明附着定理，而使用它确定合法的附着框架，并在此基础上推导普通拓扑与特征数。

选择标准 Stein 四球 $B^4$，把一个 Legendrian 链环

$$
 K_1\cup\cdots\cup K_m\subset(S^3,\xi_{\rm std})
$$

作为互不相交的附着圈，每个成分用上述接触 $(-1)$ 框架附着一个二手柄，得到 Stein 域 $X$，其边界记为 $(Y,\xi)$。光滑手柄分解只有一个零手柄和 $m$ 个二手柄，因此其整数胞腔链的非零维数只有零与二。故

$$
 \pi_1(X)=0,\qquad H_2(X;\mathbb Z)\simeq\mathbb Z^m,
 \qquad \chi(X)=1+m.
 \tag{53.3}
$$

基本群为零可直接由连通四球上仅附着二手柄（没有产生基本群的一个手柄）和 van Kampen 定理得到。

## 53.3 由手柄图读交形式

对每个附着圈 $K_i$，在 $S^3$ 中选择有向 Seifert 曲面，将内部分别推进四球，并与对应二手柄的核心圆盘粘合，得到代表整数 $H_2(X)$ 基的闭有向曲面类 $e_i$。这些代表不要求彼此不交。其在相对二手柄链群中正好为每个核心生成元，所以确构成基。

交形式计算遵循手柄附着的标准几何规则，可从法向推离来理解：

- 对角交数 $e_i\cdot e_i$ 是沿附着圈闭合的曲面法丛相对 Seifert 平凡化的扭转次数，即普通手柄框架系数 $tb(K_i)-1$。
- 对不同的 $i,j$，闭曲面交数等于附着圈之间在 $S^3$ 中的链接数。可用一个附着圈的 Seifert 曲面与另一附着圈的代数交数读出；将相应交点推入四球并接核心，就是四维交数。这里定向同时符合 $\partial B^4=S^3$ 的外法向约定。

因此交形式矩阵为

$$
 \boxed{Q_{ij}=
  \begin{cases}
   tb(K_i)-1,&i=j,\\
   \operatorname{lk}(K_i,K_j),& i\ne j.
  \end{cases}}
 \tag{53.4}
$$

此处所有手柄框架是光滑整数，而非接触手术的统一系数 $-1$；链环中的链接数也会影响交形式。矩阵的实对称签名 $\sigma(Q)$ 即 $X$ 的签名（当交形式退化时取正负特征值之差、忽略零方向）。

## 53.4 边界同调为何等于交矩阵的余核

Poincaré–Lefschetz 对偶给 $H_2(X,Y;\mathbb Z)\simeq H^2(X;\mathbb Z)\simeq\mathbb Z^m$，最后一步用 $H_1(X)=0$。边界长正合列中有

$$
 H_2(X)\longrightarrow H_2(X,Y)
   \longrightarrow H_1(Y)\longrightarrow H_1(X)=0.
$$

在 (53.3) 的基及其对偶基下，第一箭头恰由交形式 $Q$ 给出：将绝对曲面看作相对循环后，对每个绝对曲面取交数，正好给出矩阵的一列。于是

$$
 \boxed{H_1(Y;\mathbb Z)\simeq\operatorname{coker}Q.}
 \tag{53.5}
$$

若 $\det Q\ne0$，则边界为有理同调三球（用闭定向三维流形的 Poincaré 对偶），且 $|H_1(Y;\mathbb Z)|=|\det Q|$。若 $Q$ 奇异，边界一阶同调具有自由部分，其秩等于 $m-\operatorname{rank}Q$。通过 Smith 正规形还可计算挠群的分解。这也与纽结理论中由手术关系写一阶同调呈示的描述一致。

## 53.5 单个零结与两成分链环的例子

标准 Legendrian 零结可取有两个尖点而无交叉的前投影，因第十七章的公式 $tb=w-c/2$（$c$ 是尖点数），有 $tb=-1$，旋转数零。一次接触 $(-1)$ 手术的光滑框架为 $-2$，所以 Stein 域的交形式 $Q=(-2)$，$\chi=2,\sigma=-1$，其边界在光滑拓扑上是 $-2$ 框架的零结手术，即一个阶二透镜空间。

在此 Legendrian 零结上进行 $k\ge0$ 次稳定化，$tb=-1-k$。故手术框架 $-(k+2)$，边界光滑型均为相同负整数零结手术所得到的透镜空间（具体 $L(p,q)$ 命名的方向随约定，此处以有向手术固定）。其中 $p=k+2$，所以 $H_1(Y)=\mathbb Z/p$。

再考虑一个两成分链环的假设手柄数据：$tb(K_1)=-1,\ tb(K_2)=-2,\ \operatorname{lk}(K_1,K_2)=1$。若按以上构造附着，则

$$
 Q=\begin{pmatrix}-2&1\\1&-3\end{pmatrix}.
 \tag{53.6}
$$

其行列式五、迹负五，故两特征值都负，$\sigma=-2,\chi=3$。因为条目中有一，Smith 第一个不变量为一，第二个为五，故 $H_1(Y)=\mathbb Z/5$。这和同样框架但互不链接的两成分链环的群 $\mathbb Z/2\oplus\mathbb Z/3$ 不同。下一章将进一步读出旋转数怎样控制复切丛的 Chern 类及边界平面场，而这一信息没有进入 (53.4)。

## 习题

<div data-mb-exercise="ch53-ex01">

**练习 53.1。** 对 $tb=-4$ 的 Legendrian 纽结，写出接触 $(-1)$ 手术对应的普通框架系数及新子午线的斜率。

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2。** 标准 Legendrian 零结先进行三次稳定化，再作接触 $(-1)$ 手术。求 Stein 域的交形式、Euler 特征、签名与边界一阶同调群。

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3。** 若某两成分 Legendrian 链环手柄数据为 $tb(K_1)=-2,tb(K_2)=-1,\operatorname{lk}(K_1,K_2)=2$，求 $Q$、行列式、签名、一阶同调及 $\chi(X)$。

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4。** 对普通手柄框架矩阵 $Q=\begin{pmatrix}-2&2\\2&-2\end{pmatrix}$，计算其 Smith 正规形及边界一阶同调。解释为什么不能在这里把边界称作有理同调三球。

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5。** 从配边对 $(X,Y)$ 的长正合列以及 Poincaré–Lefschetz 对偶独立推出 (53.5)，说明边界群与 Stein 域自身的 $H_1(X)$ 不是同一个群。

</div>

[查看本章题解](SOLUTIONS.md#第五十三章)
