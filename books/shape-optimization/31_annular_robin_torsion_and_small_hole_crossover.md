# 第三十一章　给小孔也加 Robin 条件，何时能看见 Dirichlet 的对数损失

在平面圆盘中心挖一个小孔，若孔壁固定为零，扭转刚度会损失一个对数尺度的量，远大于挖掉的面积。若孔壁也允许带 Robin 条件的位移，这个损失还能剩多少？环形域把答案减到两个径向边界模态，其中一个只看内外边界通量的差。它的特征值恰提供了参数从温和边界过渡到近似固定边界的尺度。

## 31.1 外法向在内圈换了方向

令 $\Omega_{a,b}=\{a<|x|<b\}$，$0<a<b$，$L=\log(b/a)$。沿用[圆环零边值解](22_annular_torsion_exact_formula_and_equal_area_deficit.md)，记 $C=(b^2-a^2)/(4L)$。则
$$
u_D(r)=\frac{a^2-r^2}{4}+C\log(r/a),\qquad
T_D(\Omega_{a,b})=\frac{\pi(b^4-a^4)}8-\frac{\pi(b^2-a^2)^2}{8L}.
$$
外法向在内圈为 $-\partial_r$，在外圈为 $\partial_r$，所以 $q=-\partial_\nu u_D$ 在两圈上分别是
$$
q_a=C/a-a/2,\qquad q_b=b/2-C/b.
\tag{31.1}
$$
按边界长度给权，$2\pi(aq_a+bq_b)=\pi(b^2-a^2)$，这也核查了内圈符号。

两个分别恒定的边界迹 $g_a,g_b$ 有唯一径向调和延拓 $g_a+(g_b-g_a)\log(r/a)/L$。其外法导数向量是
$$
\left(\frac{g_a-g_b}{aL},\frac{g_b-g_a}{bL}\right).
$$
在内积 $2\pi a g_a h_a+2\pi b g_b h_b$ 下，求得常模式 $(1,1)$，以及与常数正交的径向模式 $(b,-a)$，特征值为
$$
\sigma_{\mathrm{rad}}=\frac{a+b}{abL}.
$$
这**不是**在断言它是整个 Steklov 谱的第一正值。因为 $q$ 本身径向，只要这个二维不变空间就够算出 (30.2) 中的非零项。

## 31.2 一正一零两项精确补偿

设 $A=\pi(b^2-a^2),P=2\pi(a+b)$，边界通量的正交余量平方为
$$
Q=\frac{2\pi ab}{a+b}(q_a-q_b)^2.
$$
这是有权重的两点方差乘总长度，而非直接取两个边界通量的平方和。由[边界谱公式](30_robin_torsion_and_steklov_boundary_resolvent.md)得到
$$
T_\beta(\Omega_{a,b})
=T_D(\Omega_{a,b})+\frac{A^2}{\beta P}+\frac{Q}{\beta+\sigma_{\mathrm{rad}}}.
\tag{31.2}
$$
这样的表示显式暴露了两个不同的尺度：常数部分首先付出 $1/\beta$，内外通量差才与 $\sigma_{\mathrm{rad}}$ 竞争。半径 $b$ 的无孔盘上 $\sigma>0$ 的系数都为零，其对应结果是 $T_\beta(B_b)=\pi b^4/8+\pi b^3/(2\beta)$。

## 31.3 小孔并非总留下对数损失

固定 $b$，令 $a\downarrow0$。记 $M=\pi(b^2-a^2)^2/(8L)$，即上式 Dirichlet 部分出现的对数项；记 $R=Q/\sigma_{\mathrm{rad}}$。代入 (31.1)，有
$$
R=2\pi L(C-ab/2)^2
=M-\frac{\pi ab(b^2-a^2)}2+\frac{\pi a^2b^2L}2.
\tag{31.3}
$$
从 (31.2) 作差后，盘和圆环的 Robin 扭转刚度差可精确写为
$$
T_\beta(B_b)-T_\beta(\Omega_{a,b})
=\frac{\pi a^4}{8}+
\frac{\pi}{2\beta}\left[b^3-(b-a)^2(a+b)\right]
+M-\frac{R}{1+\beta/\sigma_{\mathrm{rad}}}.
\tag{31.4}
$$
由于 $R-M=O(a)$、方括号也是 $O(a)$，若 $\beta$ 始终有正的下界，且 $\beta/\sigma_{\mathrm{rad}}\to\lambda\in[0,\infty]$，便有
$$
L\bigl(T_\beta(B_b)-T_\beta(\Omega_{a,b})\bigr)
\longrightarrow \frac{\pi b^4}{8}\frac{\lambda}{1+\lambda},
\tag{31.5}
$$
其中 $\lambda=\infty$ 时分式取一。证明只需把 (31.4) 末两项写成 $M\lambda_a/(1+\lambda_a)+(M-R)/(1+\lambda_a)$，其中 $\lambda_a=\beta/\sigma_{\mathrm{rad}}$。后项乘 $L$ 趋零，而 $LM\to\pi b^4/8$。故保留哪一份对数损失，取决于 $\beta$ 是否已到达约 $1/[a\log(b/a)]$ 的尺度。

尤其在固定 $\beta>0$ 时，(31.4) 的对数首项完全被补回到更低阶。再用 $\sigma_{\mathrm{rad}}^{-1}=aL(1+O(a))$ 和 $R=M+O(a)$ 展开，可得
$$
T_\beta(B_b)-T_\beta(\Omega_{a,b})
=2\pi\beta\,a\,u_{\beta,B_b}(0)^2+O(a^2 L),\qquad
u_{\beta,B_b}(0)=b^2/4+b/(2\beta).
\tag{31.6}
$$
此时首项是孔的周长乘 $\beta u_{\beta,B_b}(0)^2$，而不再是固定零边值的小孔对数尺度。证明用的是同心圆的通量结构；它也指明，当 $\beta$ 随孔半径趋零时，不能忽略 (31.4) 中单独的常数谱项。

## 习题

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 取 $a=1,b=2$，写出两个法通量、$\sigma_{\mathrm{rad}}$，以及 (31.2) 中常数模那一项。用总通量检验两个符号。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 从 (31.3)–(31.4) 逐项展开固定 $\beta$ 时的一次系数，核对可以整理为 (31.6) 的圆盘中心值平方。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 令 $\sigma=\sigma_{\mathrm{rad}}(a,b)$。分别取 $\beta=\sqrt{\sigma}$、$\beta=\sigma$、$\beta=\sigma^2$，求 (31.5) 中保留下来的 Dirichlet 对数首项比例。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 证明任意 $0<a<b$ 都有 $q_a>q_b$，从而第二条径向谱项不会消失。可用 $b/a=e^L$ 化简不等式。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 在 $a=1,b=2$ 的圆环上，用调和函数 $v(x_1,x_2)=x_1$ 作首个正 Steklov 值的试验函数，证明该首值严格小于 $\sigma_{\mathrm{rad}}$。

</div>

[查看本章题解](SOLUTIONS.md#第三十一章)
