# 第二十九章　从流形的平方删掉对角线，会在哪些上同调里增加关系

两个有序点可以在同一闭流形上独立移动，惟一禁令是不能相撞。拓扑上就是从流形的平方删去对角线。删掉任意子集往往会添出新洞，但对角线这里有一个特殊之处：它在乘积投影下恰好回到原流形，迫使 Thom 长正合列中的 Gysin 映射单射。因此这次删去碰撞不会增加新的上同调生成元，只把碰撞的对偶类及其倍数变成零。

## 29.1 碰撞处的法向，是两点的速度差

设 $M$ 为闭连通光滑 $n$ 维流形，$n\ge1$。本章全部上同调取系数域 $\mathbb F_2$。记对角嵌入为 $\Delta:M\hookrightarrow M\times M$，开放补空间为 $F_2(M)$。在 $(x,x)$ 处，$T_xM\oplus T_xM$ 中的对角向量 $(v,v)$ 是切向，所以映射 $(u,v)\mapsto u-v$ 给法商丛与 $TM$ 的同构。也就是说，决定碰撞是否解除的无穷小方向是两个点的相对速度，而不是公共速度。

由管状邻域、切除和模二 Thom 同构，配对 $(M\times M,F_2(M))$ 的长正合列写成

$$
\cdots\longrightarrow H^{k-n}(M)
\xrightarrow{\Delta_!}H^k(M\times M)
\xrightarrow{j^*}H^k(F_2(M))
\longrightarrow H^{k-n+1}(M)\xrightarrow{\Delta_!}\cdots .
\tag{29.1}
$$

这里 $\Delta_!$ 是由 Thom 类延拓得到的 Gysin 映射，满足 Poincaré 对偶的积分配对公式：对互补次数的 $\alpha$ 和 $b$，

$$
\langle \Delta_!(\alpha)\smile b,[M\times M]_2\rangle
=\langle \alpha\smile\Delta^*b,[M]_2\rangle .
\tag{29.2}
$$

这是本章使用的标准 Thom–Gysin 输入。因为用模二系数，$M$ 和法丛都不需要可定向。

## 29.2 对角推前的像是一个主理想

**定理 29.1（双点构型的上同调环）。** 设 $D=\Delta_!(1)\in H^n(M\times M)$ 是对角线的模二 Poincaré 对偶类，则限制映射诱导

$$
H^*(F_2(M);\mathbb F_2)\cong
H^*(M\times M;\mathbb F_2)/(D).
\tag{29.3}
$$

特别地，记 $P_M(t)=\sum_k\dim H^k(M)t^k$，则

$$
P_{F_2(M)}(t)=P_M(t)^2-t^nP_M(t).
\tag{29.4}
$$

**证明。** 若 $0\ne\alpha\in H^r(M)$，由模二 Poincaré 对偶，存在 $\beta\in H^{n-r}(M)$ 使 $\langle\alpha\smile\beta,[M]_2\rangle=1$。在 (29.2) 中取 $b=\pi_1^*\beta$；因 $\Delta^*\pi_1^*$ 为恒等，得 $\Delta_!(\alpha)\ne0$。于是 (29.1) 中两端的 Gysin 映射在各次数均单射，$j^*$ 满射且核为 $\operatorname{im}\Delta_!$。

由投影公式，$\Delta_!(\alpha)=\pi_1^*\alpha\smile D$，所以该像包含于 $(D)$。反过来，对任意 $b\in H^*(M\times M)$，$b\smile D=\Delta_!(\Delta^*b)$，给出另一包含。故 $j^*$ 诱导环同构 (29.3)。各次数减去一个移位后的 $H^*(M)$ 副本，用域系数 Künneth 公式即得 (29.4)。

实际计算 $D$ 不必从管状邻域重做。若 $(e_i)$ 是 $H^*(M)$ 的一组分次齐次基，$(e_i^\vee)$ 是满足 $\langle e_j\smile e_i^\vee,[M]_2\rangle=\delta_{ji}$ 的对偶基，则

$$
D=\sum_i \pi_1^*e_i\smile\pi_2^*e_i^\vee.
\tag{29.5}
$$

用两因子的外积作测试类 $b$，右端恰与 $\Delta^*b$ 配对，因此由 (29.2) 和乘积 Poincaré 对偶可核对 (29.5)。

## 29.3 两个模型：球面和曲面

若 $M=S^n$，记两个因子的顶次类为 $u_1,u_2$。标准基及对偶基是 $1,u$ 与 $u,1$，故 $D=u_1+u_2$。删掉对角线后两顶次类变为同一类，环为 $\mathbb F_2[u]/(u^2)$，$|u|=n$，和[球面双点到对跖球的形变](28_spherical_two_point_configuration_and_deleted_product.md)一致。

对闭可定向亏格 $g$ 曲面 $\Sigma_g$，$P_M(t)=1+2gt+t^2$。代入 (29.4) 得

$$
P_{F_2(\Sigma_g)}(t)=1+4gt+(4g^2+1)t^2+2gt^3.
$$

四次类被删掉，三次类却可能保留；即使 $g=1$，删积也不是只剩几条独立环路。这个计算是有序构型的：忘掉顺序以后，不能在特征二用对交换作用取不变量来代替商空间的上同调。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 对每个 $x\in M$，用速度差写出对角线法商丛到 $TM$ 的同构。解释为什么模二 Thom 同构的次数移位恰好是 $n$。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 从 (29.5) 直接求 $S^n$ 的对角类，并用环商求 $F_2(S^n)$ 的上同调。为什么删去的关系不会把两个顶次生成元都杀掉？

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 对可定向闭曲面 $\Sigma_g$，计算有序双点空间的模二 Betti 数与 Euler 示性数。将 Euler 数写成 $\chi(\Sigma_g)$ 的表达式再核对一次。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 对 $M=\mathbb RP^2$ 求对角类与有序双点空间的上同调环。记限制后的两份一次类为 $a,b$，判断 $(a+b)^2,(a+b)^3$ 是否为零。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 利用二维环面的群结构，构造 $F_2(T^2)$ 到 $T^2\times(T^2\setminus\{0\})$ 的同胚。独立计算这里的 Betti 数，与 (29.4) 比较。

</div>
