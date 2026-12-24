# 第三十五章　把点层拉回来，就能补齐例外曲线

上一章已经把旧曲面的层与一个例外对象放进吹起后的导出范畴，但正交只说明两组不会在一个方向上干扰，不说明它们够不够用。要看到生成性，可以把中心点的层拉回：普通拉回留下例外曲线的结构层，导出拉回还多出一个负一次项。用这个三角同时得到两份生成线丛，就能处理整个例外曲线，而不必把一般吹起公式当作黑箱。

## 35.1　点的 Koszul 消解拉回后为什么多留一层

沿用[上一章](34_point_blowup_pushforward_and_exceptional_sheaf.md)的 $X,Y,\pi,i,E,T_E$。记 $k_p$ 为点 $p$ 上的剩余域层。取两条相交于 $p$ 的直线，给出 $k_p$ 的 Koszul 消解；在 $p$ 所在仿射图，以 $x,y$ 为方程，箭头依次是列 $(-y,x)^{\mathsf T}$ 和行 $(x,y)$，末项 $\mathcal O_X$ 放在次数零。

**命题 35.1（点层的导出拉回）。** $L\pi^*k_p$ 只在次数 $-1,0$ 有非零上同调层，分别为 $T_E$ 与 $i_*\mathcal O_E$。特别地，它有截断三角
$$
T_E[1]\longrightarrow L\pi^*k_p
\longrightarrow i_*\mathcal O_E\longrightarrow T_E[2].
\tag{35.1}
$$

**证明。** Koszul 消解由向量丛组成，可逐项拉回。在图 $y=xt$ 上，两箭头是 $x(-t,1)^{\mathsf T}$ 和 $x(1,t)$。$x$ 不是零因子，第一箭头单射，末项的余核为 $k[x,t]/(x)$。中间余循环是由 $(-t,1)^{\mathsf T}$ 自由生成，余边界为它的 $x$ 倍，故负一次上同调是例外曲线上的一条线。在另一图 $x=uy$ 上，两箭头是 $y(-1,u)^{\mathsf T}$ 与 $y(u,1)$，而中间余循环的生成元可取 $(-1,u)^{\mathsf T}$。在交上它恰为第一图的生成元乘 $u=t^{-1}$。这和射影直线的 $\mathcal O_E(-1)$ 的两个标架的关系相同，所以负一次层粘为 $T_E$，而零次层粘为 $i_*\mathcal O_E$。离开 $E$ 时吹起同构且点层为零，故已计算全部。两个相邻非零次数的截断三角便是 (35.1)。$\square$

这里说的是上同调层及其截断三角，没有把这个三角假定为分裂。特别是，若改用普通拉回只看到零次那层，就看不到为何 $\mathcal O_E(-1)$ 已在这份计算里自然出现。

## 35.2　从例外曲线上的两条线丛生成整块

**定理 35.2（射影平面单点吹起的半正交分解）。** 有
$$
D^b_{\rm coh}(Y)=
\left\langle T_E,\ L\pi^*D^b_{\rm coh}(X)\right\rangle.
\tag{35.2}
$$
这里首项指 $T_E$ 生成的厚三角子范畴，次项是全忠实拉回的像；正交方向是从次项到首项所有次数的导出 Hom 都为零。任一对象都有一个三角，其第一项来自次项、第三项来自首项。

**证明。** 先记由两项共同生成的厚子范畴为 $\mathcal C$。$L\pi^*k_p$ 与 $T_E[1]$ 都在其中，由 (35.1) 得 $i_*\mathcal O_E$ 也在其中。[第二十八章](28_projective_line_diagonal_and_two_line_bundle_resolution.md)的对角分解证明 $\mathcal O_E(-1),\mathcal O_E$ 生成 $D^b_{\rm coh}(E)$。闭嵌入的推前 $i_*$ 正合，保持移位与锥，因此所有 $i_*D^b_{\rm coh}(E)$ 的像都在 $\mathcal C$。这里只用到推前的正合性，不需要声称 $i_*$ 在导出范畴全忠实。

若一份相干层 $\mathcal F$ 的集合支撑包含于 $E$，则 $I_E^N\mathcal F=0$ 对某个 $N$ 成立：在有限仿射覆盖上由有限生成与根理想判据取得局部指数，再取统一上界。滤过 $I_E^j\mathcal F$ 的各相邻商被 $I_E$ 杀掉，因而是 $E$ 上相干层的闭嵌入推前。接连用这些短正合列的三角，得到 $\mathcal F\in\mathcal C$。同样，对有界复形若各上同调层都支撑于 $E$，按次数截断即可归入 $\mathcal C$。

对任意 $F\in D^b_{\rm coh}(Y)$，取伴随余单位的三角
$$
L\pi^*R\pi_*F\longrightarrow F\longrightarrow G
\longrightarrow (L\pi^*R\pi_*F)[1].
\tag{35.3}
$$
在 $Y\setminus E$ 上，$\pi$ 是同构，余单位是恒等。故 $G$ 的各上同调层均支撑于 $E$，所以 $G\in\mathcal C$。三角的第一项已来自 $X$，因而 $F\in\mathcal C$，这证明生成性。

还要确定 (35.3) 的第三项确在首块，而不是仅在两块的生成中。对三角推前，由全忠实性（单位同构）和伴随的三角恒等式，第一箭头推前后是同构，故 $R\pi_*G=0$。令 $A=R\operatorname{Hom}(T_E,G)\otimes_k T_E$，取求值态射 $A\to G$ 的锥 $G'$。这个导出 Hom 是有限维有界的 $k$-复形，因为 $Y$ 光滑射影且两对象有界相干；因此 $A$ 在首块内。由 $R\operatorname{Hom}(T_E,T_E)=k[0]$，求值态射应用 $R\operatorname{Hom}(T_E,-)$ 后是同构，所以 $R\operatorname{Hom}(T_E,G')=0$。又 $R\pi_*A=R\pi_*G=0$，有 $R\pi_*G'=0$，由伴随得到 $R\operatorname{Hom}(L\pi^*B,G')=0$ 对所有 $B$。由于这两项生成全部范畴，所有对象到 $G'$ 的态射皆零，特别是恒等态射为零。于是 $G'\simeq0$，而 $G\simeq A$ 确在首块。最后，由上一章命题 34.3 的半正交性得到 (35.2)。$\square$

对任意 $X$ 上的线丛 $L$，沿相反方向的导出 Hom 可直接用 (34.1) 算：
$$
R\operatorname{Hom}_Y(T_E,\pi^*L)\simeq L_p[-1].
\tag{35.4}
$$
确实，作用 $R\operatorname{Hom}_Y(-,\pi^*L)$ 后的第二箭头是 $R\Gamma(Y,\pi^*L(-E))\to R\Gamma(Y,\pi^*L)$。它的锥是 $R\Gamma(E,\pi^*L|_E)=L_p[0]$，所以导出 Hom 本身为该锥的移位 $[-1]$，其一次上同调是 $L_p$。这里 $L_p$ 表示在 $p$ 的纤维，而不是局部茎。

结合第三十至三十一章的平面生成簇，(35.2) 给 $T_E,\mathcal O_Y,\pi^*\mathcal O_X(1),\pi^*\mathcal O_X(2)$ 一个满例外序列。它不是强例外序列，因为 (35.4) 给从第一项到后续线丛的一阶非零 Ext。这是 [Orlov 的吹起公式原文](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=929&wshow=paper) 的点中心例子；这里用图上的 Koszul 计算和支撑滤过独立完成。

## 习题

[查看本章题解](SOLUTIONS.md#第三十五章)

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 在 $x=uy$ 图上独立计算 Koszul 拉回的两个非零上同调层，并核对中间上同调的局部生成元在交上与第一图相差 $u$，不是 $u^{-1}$。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 令 $\mathcal O_{2E}=\mathcal O_Y/I_E^2$。写出它的两步支撑滤过及相邻分量，解释它属于定理证明中的 $\mathcal C$，但这条处于层范畴的短正合列不分裂。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 对平面线丛 $L$，把除子列 (34.1) 张量 $\pi^*L$，说明它给 $T_E\otimes_k L_p$ 到 $\pi^*L$ 的一个非零一阶扩张类。为何这与 (35.4) 的维数相符？

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 对 $F=\mathcal O_Y(E)$，具体识别 (35.3) 的余单位和锥。再对 $F=\mathcal O_Y(-E)$，用上一章的 $R\pi_*F=I_p$ 与 (35.1) 算出锥是哪个移位。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 若 $F$ 满足 $R\operatorname{Hom}(T_E,F)=0$ 和 $R\pi_*F=0$，不直接引用投影公式，证明 $F=0$。若仅假设第二个等式，举出非零反例，并说明在 (35.3) 的哪一块找到它。

</div>
