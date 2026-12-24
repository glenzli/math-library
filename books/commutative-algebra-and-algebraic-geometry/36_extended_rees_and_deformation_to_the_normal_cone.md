# 第三十六章　法锥退化怎样从一次整体吹起中切出来

对平面原点做退化，缩放后的坐标能在零时刻留下切平面。但把原点换成曲面里的一条曲线，两处局部坐标未必有同一把尺子，缩放后的坐标怎样粘起来？就算每张图都能算完，还要弄清这些图在同一个空间里占什么位置。本章把前面分开构造的扩展 Rees 代数和吹起认成同一张图，并把它旁边多出的那一部分也算出来：它究竟是原空间的一份副本，还是法锥的无穷远边界？

## 36.1　把扩展 Rees 代数认成参数方向的图

设 $X$ 为域 $k$ 上的有限型概形，$Z\hookrightarrow X$ 是由理想层 $\mathcal I$ 定义的闭子概形。在仿射开集 $\operatorname{Spec}R\subseteq X$ 上，记对应理想为 $I$。沿用[第十九章](19_extended_rees_algebras_and_flat_tangent_deformations.md)的环
$$
D(R,I)=R[t,I/t]\subseteq R[t,t^{-1}],
\qquad
D(R,I)[t^{-1}]=R[t,t^{-1}],\qquad
D(R,I)/(t)=\operatorname{gr}_I R .
\tag{36.1}
$$
这里 $I/t$ 表示各个 $f/t$，$f\in I$，不表示添加整个 $t^{-1}$。将 $r\in R$ 倒置后，$I^n$ 的系数局部化为 $(IR_r)^n$，故 $D(R,I)_r=D(R_r,IR_r)$。这些等同在连续两次局部化下相容，所以 $\operatorname{Spec}D(R,I)$ 粘成概形 $\mathcal D_Z X$。由第十九章的仿射平坦性和 (36.1)，$\mathcal D_Z X$ 在 $\mathbb A^1_k$ 上平坦，限制到 $t\ne0$ 是 $X\times\mathbb G_m$，零纤维是 $C_Z X=\operatorname{Spec}_Z(\bigoplus_{n\ge0}\mathcal I^n/\mathcal I^{n+1})$。

**命题 36.1（两份闭子概形不应混淆）。** 在 $\widetilde W=\operatorname{Bl}_{Z\times\{0\}}(X\times\mathbb A^1_k)$ 中，记 $S$ 为 $X\times\{0\}$ 的严格变换，即 $t=0$ 且不在中心上的部分拉回后的概形论闭包。则
$$
S\simeq\operatorname{Bl}_Z X,\qquad
\mathcal D_Z X\simeq\widetilde W\setminus S .
\tag{36.2}
$$
此外，$\mathcal D_Z X$ 带自然的闭嵌入 $Z\times\mathbb A^1_k\hookrightarrow\mathcal D_Z X$，零纤维上的这个嵌入是法锥的零截面。

**证明。** 在 $\operatorname{Spec}R[t]$ 上，中心理想为 $(I,t)$。用 $s$ 记吹起 Rees 代数的齐次变量，它与形变参数 $t$ 不同。[第三十五章](35_blowup_charts_exceptional_divisor_and_normal_line.md)的参数图 $D_+(ts)$ 的环恰为 $D(R,I)$。在由 $f\in I$ 给出的其余标准图上，记
$$
C_f=R[I/f]\subseteq R_f,\qquad w_f=t/f .
$$
图环是 $C_f[w_f]$。这是多项式环，因为 $t$ 在 $R_f[t]$ 中独立，而 $w_f=t/f$ 只用单位做换元。在这张图上，例外除子方程为 $f=0$，参数方向图的重叠由 $w_f\ne0$ 定义；全体零纤维则由 $f w_f=0$ 定义。

在中心之外，零纤维在这张图里是 $V(w_f)\cap D(f)$。其概形论闭包的理想是映射 $C_f[w_f]\to (C_f)_f$（先令 $w_f=0$，再倒置 $f$）的核。$C_f$ 本已嵌在 $R_f$，非空图上乘 $f$ 无核，因此这个核恰是 $(w_f)$。这些 $V(w_f)$ 的坐标环和重叠比值 $g/f$ 正是 $\operatorname{Bl}_Z X$ 的图。在参数方向图上，例外理想由 $t$ 生成，该图中没有任何位于中心之外的零纤维点，所以严格变换在这里为空。由各图的重叠描述即得 (36.2)。

逐系数模掉 $I$，得到满射 $D(R,I)\to(R/I)[t]$。它在 $\mathcal D_Z X$ 上给出所求闭嵌入，分母为 $t$ 的那些 $f/t$ 都映成零。在 $t\ne0$ 时这是原来的 $Z$，在 $t=0$ 时它是 $\operatorname{gr}_I R\to R/I$ 的分次增广。构造与局部化交换，因此全局粘合。$\square$

## 36.2　完整的零纤维中怎样见到无穷远

令 $E'$ 为 $\widetilde W$ 的例外除子。总零纤维并非只有 $E'$：在 $f$ 图上的 $f w_f=0$ 同时记下了 $f=0$ 和 $w_f=0$。由于 $w_f$ 是多项式变量，一个 $f$ 的倍数若常数项为零，便属于 $(fw_f)$；具体地，把其作为 $w_f$ 的多项式看，所有正次项的系数仍在 $(f)$。故
$$
(f)\cap(w_f)=(f w_f)
$$
在 $C_f[w_f]$ 中成立。参数图只有 $E'$ 一边，于是 $\widetilde W$ 的零纤维是 $E'$ 与 $S$ 的概形论并。两者的概形论交由 $(f,w_f)$ 给出，在 $S$ 上正是 $\operatorname{Bl}_Z X$ 的例外除子。

**定理 36.2（例外部分是法锥的射影完备化）。** 设 $T$ 为一个新的一次齐次变量，则局部于 $Z$ 有
$$
E'\simeq\operatorname{Proj}_{R/I}\bigl((\operatorname{gr}_I R)[T]\bigr),\qquad
E'\cap S=\operatorname{Proj}_{R/I}\operatorname{gr}_I R .
\tag{36.3}
$$
第二个概形是 $T=0$ 的无穷远部分。其补集 $D_+(T)\subset E'$ 是整个仿射法锥。

**证明。** 第三十五章把例外除子写成中心关联分次环的相对 $\operatorname{Proj}$。计算 $(I,t)^n$ 的 $t^j$ 系数：当 $j<n$ 时系数在 $I^{n-j}$ 中，当 $j\ge n$ 时任意。商去 $(I,t)^{n+1}$ 后只保留 $0\le j\le n$，各系数成为 $I^{n-j}/I^{n-j+1}$。乘法把 $t$ 的次数相加，且对应系数在关联分次环中相乘，所以
$$
\operatorname{gr}_{(I,t)} R[t]\cong (\operatorname{gr}_I R)[T].
$$
参数图在 $E'$ 上就是 $T\ne0$。把每个 $n$ 次齐次系数 $a$ 送到 $a/T^n$ 得到 $D_+(T)$ 的零次环，也就是 $\operatorname{gr}_I R$。在 $f$ 图与 $E'$ 相交处，$T$ 除以 $f$ 的一次类等于 $w_f$；所以 $V_+(T)$ 在这些图里逐概形等于 $E'\cap S$，给出 (36.3)，而不仅是比较补集的点集。$\square$

**例 36.3（平面原点）。** 取 $I=(x,y)$。参数图为 $k[t,u,v]$，拉回满足 $x=tu,\ y=tv$。它的零纤维为 $k[u,v]$，零截面是 $u=v=0$。全吹起的 $x$ 图为 $k[x,\eta,w]$，其中 $y=x\eta,\ t=xw$。零纤维方程 $xw=0$ 左边的 $x=0$ 属于例外平面，$w=0$ 属于原平面的吹起；两者的交在该图里由 $x=w=0$ 给出一条仿射线。两个原坐标图粘起来，它是 $E'=\mathbf P^2_k$ 中的无穷远直线。参数图看到的是 $E'$ 中的仿射切平面，不是这条无穷远直线。

当 $Z\hookrightarrow X$ 是余维 $c$ 的正则嵌入，第三十四章的法锥计算使 (36.3) 局部成为 $\mathbf P^c$ 连同一个 $\mathbf P^{c-1}$ 超平面。若嵌入不正则，这两个空间可以不再是射影空间丛。这个差别发生在形变的几何里，不只是选用记号的差别。一般构造可参照 [Fulton, *Intersection Theory*, 第五章](https://link.springer.com/chapter/10.1007/978-1-4612-1700-8_6)，其中把特殊纤维放在射影参数线的另一端。

## 习题

[查看本章题解](SOLUTIONS.md#第三十六章)

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在 $X=\operatorname{Spec}k[x,y,z]$ 中取 $Z=V(x,y)$。写出吹起 $(x,y,t)$ 的三张标准图的环，并核对参数图与 $x$ 图怎样重叠。确定整个例外除子、无穷远部分和参数图零纤维在 $Z$ 上分别是什么。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 在 $\mathbf P^2_k$ 中取由 $X_2=0$ 定义的直线 $Z$。用 $X_0\ne0$ 和 $X_1\ne0$ 两张图写出法锥形变局部坐标，算出零纤维中的法向坐标过渡。辨认所得线丛，并标出零截面。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 对 $R=k[x,y]$、$I=(x,y)^2$，计算 $E'$ 在中心的约化原点上的纤维。证明它是 $\mathbf P^3_k$ 中的射影二次锥，并说明其无穷远二次曲线为什么同构于 $\mathbf P^1_k$。不要把这个纤维直接等同于带厚度的整个 $E'$。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 取 $R=k[x]$、$I=(x)$。先做法锥形变，再沿 $R\to R/(x)$ 作普通换底，与先换底再做形变，结果是否同构？写出从第二种结果到第一种结果的自然闭嵌入。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 令 $\lambda\in k^\times$，在 $X\times\mathbb A^1$ 上作 $t\mapsto\lambda t$，保持 $X$ 坐标不动。说明它怎样作用在 $\widetilde W$、$D(R,I)$ 和法锥的齐次次数上，证明它固定零截面在零纤维中的像，也逐点固定无穷远边界。

</div>
