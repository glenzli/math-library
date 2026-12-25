# 第二十八章　如果一簇特征空间始终有统一谱隙，缓慢演化的误差怎样由交换子严格控制

前两章讨论谱隙窄到必须单独处理的两态交叉及相干现象。反过来，当沿整个参数区间选定的特征空间与其它谱始终保持正距离时，可以在不求整个快速振荡解的情况下给出严格近似。本章研究有限维复内积空间中的抽象自伴矩阵路径，利用正交投影的输运方程构造一个精确保持特征空间的近似演化，再通过一次交换子分部积分证明统一的 $O(\varepsilon)$ 误差。这里不把该证明用于谱隙趋零的情形。

## 28.1　慢参数下的自伴矩阵方程和选定投影

令 $H(s)$ 为复 $n$ 阶 Hermitian 矩阵，$0\le s\le S$，函数至少 $C^2$。设实值函数 $\lambda(s)$ 与正交投影 $P(s)$ 均为 $C^2$，$P$ 秩固定且 $0<\operatorname{rank}P<n$，满足
$$
 H(s)P(s)=P(s)H(s)=\lambda(s)P(s).
$$
令 $Q=I-P$，假设在 $\operatorname{im}Q$ 上的其余特征值全都与 $\lambda(s)$ 相隔至少 $g>0$，即
$$
 \operatorname{dist}(\lambda(s),\operatorname{spec}(H(s)|_{\operatorname{im}Q(s)}))\ge g .
 \tag{28.1}
$$
这是一簇同一特征值（可简并），不是若干不同特征值的任意聚簇；后者的交换子反演需额外处理。

对小参数 $\varepsilon>0$，考察矩阵传播算子
$$
 U_\varepsilon'=-\frac{i}{\varepsilon}HU_\varepsilon,
       \qquad U_\varepsilon(0)=I .
 \tag{28.2}
$$
因 $H=H^*$，生成矩阵反 Hermitian，$U_\varepsilon^*U_\varepsilon$ 的导数为零，故传播算子酉。时间变量 $s$ 是缓慢变化的参数；$\varepsilon$ 越小，相位在其上越快变化。所有范数取欧氏诱导算子范数。

## 28.2　投影导数及精确的平行输运生成元

对 $P^2=P$ 求导，
$$
 P'P+PP'=P',\qquad PP'P=0,\qquad QP'Q=0 .
 \tag{28.3}
$$
因此投影导数在 $\operatorname{im}P\oplus\operatorname{im}Q$ 的分块中只有非对角部分。定义交换子
$$
 K(s)=[P'(s),P(s)]=P'P-PP'.
$$
$P,P'$ 都是 Hermitian，故 $K^*=-K$。另有
$$
 [K,P]=P'P+PP'=P'
 \tag{28.4}
$$
且 $PKP=QKQ=0$。这一 $K$ 正是移动投影需要的生成元。

定义近似传播算子
$$
 U_A'=\left(-\frac i\varepsilon H+K\right)U_A,
            \qquad U_A(0)=I .
 \tag{28.5}
$$
虽然它和原传播的方程只差一个 $O(1)$ 生成元项，但我们会证明其解仍与原传播统一接近。

**命题 28.1（投影交织关系）。** $U_A$ 酉，且
$$
 U_A(s)^*P(s)U_A(s)=P(0),\qquad
 P(s)U_A(s)=U_A(s)P(0).
 \tag{28.6}
$$

**证明。** (28.5) 生成元仍为反 Hermitian，因此 $U_A$ 酉。对第一个式子左侧求导，得到
$$
 U_A^*\{P'+(i/\varepsilon)[H,P]+[P,K]\}U_A .
$$
由 $H$ 与 $P$ 交换及 (28.4)，括号内为零，故该矩阵常值等于 $P(0)$。分别乘 $U_A,U_A^*$ 即得等价的第二式。证毕。

因此若初始向量处于 $\operatorname{im}P(0)$，由 $U_A$ 得到的向量始终准确落在当前的 $\operatorname{im}P(s)$ 内。这不是预先假设的跟踪性质，而是生成元中 $K$ 所保证的精确代数结果。

## 28.3　谱隙怎样帮助反解一个交换子

定义约化预解算子 $R(s)$ 在 $\operatorname{im}P$ 上等于零，在 $\operatorname{im}Q$ 上等于 $(H-\lambda I)^{-1}$。也可统一写作
$$
 R=(H-\lambda I+P)^{-1}Q .
 \tag{28.7}
$$
矩阵 $H-\lambda I+P$ 在选定空间上为 $I$、在余空间上无零特征值，由谱隙假设可逆；它与 $Q$ 交换，故 $R=R^*$，$RP=PR=0$，$(H-\lambda I)R=R(H-\lambda I)=Q$。又 $\|R\|\le1/g$，矩阵求逆在可逆矩阵上光滑，因此 $R$ 至少 $C^1$。定义
$$
 X=R P'P+PP'R .
 \tag{28.8}
$$

**引理 28.2（交换子反解）。** $X$ 为 Hermitian 的 $C^1$ 路径，满足
$$
 [H,X]=K,\qquad \|X\|\le2\|P'\|/g .
 \tag{28.9}
$$

**证明。** (28.8) 的两项互为共轭转置，故 Hermitian；可微性来自 $R,P$ 的光滑性。第一项中的 $P$ 满足 $HP=PH=\lambda P$，所以
$$
 [H,R P'P]=(H-\lambda I)R P'P=QP'P=P'P .
$$
第二项同样给 $[H,PP'R]=-PP'(H-\lambda I)R=-PP'Q=-PP'$。合计恰为 $K$。取范数并用 $\|P\|=1$、$\|R\|\le1/g$ 即得估计。证毕。

还可以从 $HP=\lambda P$ 的导数读出 $P'$ 的可核对界：左乘 $R$、右乘 $P$ 后有
$$
 QP'P=-RH'P .
$$
由 (28.3)，$P'=QP'P+PP'Q$，这两项互为共轭转置，所以例如 $\|P'\|\le2\|H'\|/g$。这里的谱隙进入了导数及交换子反解的尺度。

## 28.4　一次分部积分得到统一绝热误差

**定理 28.3（有限区间统一谱隙下的 $O(\varepsilon)$ 界）。** 在 (28.1) 中的假设下，定义
$$
 C_S=2\sup_{0\le s\le S}\|X(s)\|
        +\int_0^S(\|X'(s)\|+\|X(s)\|\|K(s)\|)\,ds.
 \tag{28.10}
$$
则
$$
 \sup_{0\le s\le S}\|U_\varepsilon(s)-U_A(s)\|
      \le\varepsilon C_S .
 \tag{28.11}
$$
特别地，
$$
 \sup_{0\le s\le S}\|(I-P(s))U_\varepsilon(s)P(0)\|
      \le\varepsilon C_S .
 \tag{28.12}
$$

**证明。** 令 $Y=U_\varepsilon^*U_A$，由 (28.2)、(28.5) 相减求导得
$$
 Y'=U_\varepsilon^*K U_A,\quad Y(0)=I.
$$
进一步利用 $[H,X]=K$，
$$
 \frac d{ds}(U_\varepsilon^* XU_A)
 =U_\varepsilon^*\left[X'+XK+\frac i\varepsilon[H,X]\right]U_A.
$$
因此
$$
 Y(s)-I=\frac{\varepsilon}{i}\left[
 U_\varepsilon(s)^*X(s)U_A(s)-X(0)
 -\int_0^s U_\varepsilon^*(X'+XK)U_A\,d\tau
 \right].
$$
由于两个传播皆酉，左右乘它们不改变诱导范数。取范数即由 (28.10) 得 $\|Y-I\|\le\varepsilon C_S$，再乘 $U_\varepsilon$ 得 (28.11)。由交织关系 (28.6)，$(I-P(s))U_A(s)P(0)=0$，于是 (28.12) 由 (28.11) 及投影的范数界直接得到。证毕。

这里的常数明确依赖矩阵路径的光滑性、区间和谱隙。若让 $g$ 随 $\varepsilon$ 一起缩小，$R$ 及 $X'$ 可能增长，$C_S$ 不再统一有界；此前两态交叉章节之所以需要不同机制，就在于不能从 (28.11) 无条件推出跨窄隙的同一误差率。

## 28.5　把快速标量相位与几何输运分开

单独定义几何输运矩阵 $W'=KW$、$W(0)=I$。同样的计算给 $W$ 酉且 $P(s)W(s)=W(s)P(0)$。对于选定的同一特征值空间，可以直接得到
$$
 U_A(s)P(0)
 =\exp\!\left(-\frac i\varepsilon\int_0^s\lambda(t)dt\right)
                   W(s)P(0).
 \tag{28.13}
$$
因为右式求导时，一部分来自标量相位 $-i\lambda/\varepsilon$，另一部分来自 $K$；而 $W(s)P(0)$ 落在 $\operatorname{im}P(s)$，其上的 $H$ 恰为 $\lambda I$，所以它满足 (28.5) 在该初始子空间上的相同初值问题；线性方程唯一性给等式。

因此近似在选定空间内并不仅是一个固定的特征向量相位，还包含由投影路径确定的几何旋转 $W$。若投影沿闭合参数路径回到原位置，$W$ 也不一定在初始空间上成为恒等；下一章将分析这一点。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　投影导数的分块。** 对任一 $C^1$ 正交投影路径，直接推导 (28.3) 和 (28.4)，说明若某点 $P'=0$ 则该点的 $K$ 必为零。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　固定投影的精确演化。** 若 $P$ 不随参数变化、但 $H,\lambda$ 可以变化，证明 (28.11) 的右侧可以为零，且选定空间内的传播相位恰由 (28.13) 给出。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　二维实转动的约化预解。** 设 $v(s)=(\cos s,\sin s)^T$、$P=vv^T$、$H=2(I-P)$。计算 $g,R,K$，并利用 (28.8) 写出 $X$。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　显式常数的核对。** 在练习28.3的例子中，证明 $\|X\|\le1/2$、$\|X'\|\le1$、$\|K\|=1$，由此写出区间 $[0,S]$ 上 (28.11) 的一个具体误差上界。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　离开选定空间的概率界。** 若单位初态 $\psi_0$ 属于 $\operatorname{im}P(0)$，以 $\|(I-P(s))U_\varepsilon(s)\psi_0\|^2$ 定义余空间的归一化平方范数，使用 (28.12) 给出对所有 $s\in[0,S]$ 的统一界。

</div>

[查看本章题解](SOLUTIONS.md#第二十八章)
