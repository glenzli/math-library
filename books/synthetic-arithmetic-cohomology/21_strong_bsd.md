# 第21章　Birch–Swinnerton–Dyer 的秩、绝对值与符号

一个解析函数在中心的一阶数据包含两个互不替代的部分：第一个非零 Taylor 系数出现在哪一阶，它的数值又是多少。前者是秩猜想，后者是强 BSD 公式。原稿系列分阶段解决这两个问题。

在一阶 Taylor 系数已非零的例子中，若省略一个中心取值非零的局部 Euler 因子，消失阶不会改变，系数却会立即变化。由此可见秩定理无法替代首项公式；后者还要求精确的微分、格、局部因子和实际符号。

## 21.1 从秩到系数

设 $A/k$ 为数域上的阿贝尔簇，$r=\operatorname{rank}A(k)$。令 $L(A/k,s)$ 保留所有有限 Euler 因子，不含 Gamma 因子。秩版本为 $\operatorname{ord}_{s=1}L(A/k,s)=r$。19 日原稿 R 的 Theorem 1.1 先针对 $\mathbb Q$ 上椭圆曲线，两个方向分别把 $m$ 个独立点送到前 $m$ 个系数消失，再由前 $m$ 个系数消失得到 $m$ 个独立点；该原稿明确未确定一般首项系数。独立的 Finiteness 原稿声称所有数域上阿贝尔簇的 Tate–Shafarevich 群有限。

在 $\mathbb Q$ 的椭圆曲线情形，以全局最小 Weierstrass 方程的不变微分定义 $\Omega_E$，调节子使用原稿的高度规范（对称双线性配对对角值为对应 canonical height），有限处 Tamagawa 数 $c_p$，则强公式为

$$
L^{(r)}(E,1)/r!=
\frac{\Omega_E\,R_E\,\#\operatorname{Sha}(E/\mathbb Q)\prod_p c_p(E)}
{\#E(\mathbb Q)_{\rm tors}^{\,2}}.
$$

第 V 篇用秩零与一的二次扭曲 $T_0,T_1$，对秩 $r$ 曲线比较
$U(s)=L(E,s)L(T_0,s)^{r-1}/L(T_1,s)^r$。在秩等式成立时，分子分母的中心阶数相同，故 $U(1)$ 等于首项系数之比。若相对体积判据给出对应算术量的比值，且两条基准曲线的首项已校准，就能求 $E$ 的首项。这一代数消元是无条件的条件推导；基准校准、相对比较及符号则是原稿 V 的核心证明责任。

## 21.2 任意数域的规范

原稿 VII Theorem 1.1 的声明如下（外部研究结论）：对 $A/K$，以 $r=\operatorname{rank} A(K)$，$A^\vee$ 为对偶，有限处 $c_v(A)$ 为 Néron 分支群的剩余域有理点数，$D_K$ 为域判别式。取非零不变最高微分 $\omega$，有限处以 Néron 线的生成元 $\omega_v$ 归一化；实处积分覆盖全部连通分支，复处每坐标测度取 $2\,dx\,dy$、系数模平方。归一化周期为

$$
\Omega_K(A)=|D_K|^{-\dim A/2}
\prod_{v\mid\infty}\int_{A(K_v)}|\omega|_v
\prod_{v\nmid\infty}|\omega/\omega_v|_v.
$$

将 $\omega$ 改为 $a\omega$，$a\in K^\times$，乘积变化为 $\prod_v|a|_v=1$，因此独立于选取。原稿声称

$$
\frac{L^{(r)}(A/K,1)}{r!}
=\mathcal B(A/K)=
\frac{\Omega_K(A)R_K(A)\#\operatorname{Sha}(A/K)}
{\#A(K)_{\rm tors}\,\#A^\vee(K)_{\rm tors}}
\prod_{v\nmid\infty}c_v(A).
$$

对偶的挠群不能在一般阿贝尔簇时直接替换成平方。

## 21.3 确定符号

若已经知道首项绝对值，且 $L(A/K,s)$ 在 $(1,1+\varepsilon)$ 为正，写 $L(A/K,1+z)=z^ru(z)$，$z>0$，则 $u(z)>0$，连续性与 $u(0)\ne0$ 给 $u(0)>0$。仅从各 Euler 因子在 $s=1$ 为正并不能推出这一点，因乘积并未在该处绝对收敛，也可能在途中有极点。

原稿 VII 使用平滑 Frobenius 迹和界（在 $X\ge2,\varepsilon>0$，固定紧支集光滑测试 $\psi$）

$$
\sum_{v\ {\rm good}}\frac{\log q_v}{q_v}a_v
\psi(\log(q_v/X))\ll_{A,K,\psi,\varepsilon}X^\varepsilon
$$

导出 Euler 对数在 $\operatorname{Re}s>1$ 全纯且在实轴上实值，从而由指数映射带来正性和无零延拓。对高次 Euler 幂的绝对收敛另行控制；一次项正是需要非平凡抵消的部分。若该输入与原稿 IV 的绝对校准同时成立，首项绝对值加正性即得到上式完整结论。该全体深层证明及其形式化与独立核验边界在 [原始资料](SOURCES.md) 中登记。

## 练习

<div data-mb-exercise="sac-21-01">

**练习 21.1。** 若 $L(s)=(s-1)^3(2+O(s-1))$，求解析秩与 $L^{(3)}(1)$。

</div>

<div data-mb-exercise="sac-21-02">

**练习 21.2。** 某曲线秩二，基准 $L^*(T_0)=2,L^*(T_1)=3$，且 $U(1)=10$。求 $L^*(E)$。

</div>

<div data-mb-exercise="sac-21-03">

**练习 21.3。** 已知 $r=2,|u(0)|=5$ 且 $L(1+z)>0$ 对小正 $z$ 成立，求 $u(0)$。

</div>

<div data-mb-exercise="sac-21-04">

**练习 21.4。** 若一个乘积公式遗漏一个有限 Euler 因子，中心逆因子为 $4/3$，说明对秩及首项的影响。

</div>
