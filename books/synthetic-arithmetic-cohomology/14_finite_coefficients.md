# 第14章　有限系数不能靠有理截面直接张量

在 $p$ 进信息还原中，有限群系数不可缺少。然而在有理线性范畴中把截面直接与有限群作整数张量会杀掉所有有限挠元素。原稿 II 转而用有限标号的分割保留这些信息。

如果把模素数的条件变成有理向量空间，原先的不同标号在张量后会全部消失。改用布尔分割而不是数值向量，意味着系数群的加法由分割的共同细分来计算。随后还需去掉公共的标号部分并验证正合性。

## 14.1 有理张量的失败

若 $V$ 是 $\mathbb Q$ 向量空间，$B$ 是有限阿贝尔群，取正整数 $m$ 杀掉 $B$。任意纯张量 $v\otimes b=(v/m)\otimes mb=0$，故 $V\otimes_{\mathbb Z}B=0$。例如 $V=\mathbb Q,B=\mathbb Z/5$，无法从这种张量恢复系数中的五个标号。

## 14.2 Boolean 分割的有限模型

在有限集合 $X$ 上，一个函数 $f:X\to B$ 亦可视为互不相交的子集族 $(X_b)_{b\in B}$，并集为 $X$。允许空部分。加法通过共同细分定义：

$$
(X+Y)_c=\bigcup_{a+b=c}(X_a\cap Y_b).
$$

互不相交与全覆盖可逐点核对。若 $u:B\to B'$ 为同态，像的分割将 $X_b$ 按 $u(b)$ 合并。在非空有限 $X$ 上，常数函数构成与 $B$ 同构的子群；令 $W_X(B)=B^X/B$。选一点 $x_0$，映射
$f\mapsto(f(x)-f(x_0))_{x\ne x_0}$ 给 $W_X(B)\simeq B^{|X|-1}$，逆向用 $x_0$ 取零构造。它对系数同态自然，因此 $W_X$ 正合。$|X|=2$ 时有 $\log|W_X(B)|=\log|B|$。

## 14.3 原稿中的真实系数层

原稿 II Definition finite-values 在正矩形 $D$ 上用 Boolean 层 $\mathcal B_D$ 的有限分割替代具体集合的函数，除去全部落在共同子 Boolean 层 $\mathcal B_0$ 中的标号，写作 $W_D(B)$。它的精确构造依赖原稿 I Theorems 53.1、54.6、Corollary 56.1，并且原稿证明 $W_D$ 对有限系数正合，归一化长度 $\lambda W_D(B)=\log|B|$。这不是所有 Boolean 商的自动性质，有限集合模型只说明其动机。

设 $u:B\to B'$ 为有限群同态。由正合性 $W_D(\operatorname{im}u)\simeq\operatorname{im}W_D(u)$，故归一化长度为 $\log|\operatorname{im}u|$。核、像与阶数都可通过这种长度记录；想恢复整个态射图，仍需后面同态测试及自然性。

## 练习

<div data-mb-exercise="sac-14-01">

**练习 14.1。** $X$ 有四点，$B=\mathbb Z/3$，求 $|W_X(B)|$。

</div>

<div data-mb-exercise="sac-14-02">

**练习 14.2。** 在两点集合上，$f=(1,2),g=(2,0)$，系数 $\mathbb Z/3$，求和的商类。

</div>

<div data-mb-exercise="sac-14-03">

**练习 14.3。** 若 $u:\mathbb Z/6\to\mathbb Z/3$ 为模三映射，求 $\lambda\operatorname{im}W_D(u)$。

</div>

<div data-mb-exercise="sac-14-04">

**练习 14.4。** 若 $X$ 为空，常数函数映射 $B\to B^X$ 是否单射？

</div>
