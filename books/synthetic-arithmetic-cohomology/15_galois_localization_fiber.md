# 第15章　Galois 上同调的局部化图与两轴比较

将全局 cocycle 限制到各个局部 Galois 群，需要保留的不单是局部、全局群的阶，而是整个限制映射。算术局部化原稿要从截面与 Laurent 展开中恢复的是这一图。

两个全局、局部空间即使分别具有相同尺寸，映射的像也可能完全不同。因此研究处处局部条件时，应先以复形为对象，而不是为每个地方只记录上同调群的阶。同调 fiber 保存了哪些局部类能够被全局类实现。

## 15.1 Cochain fiber 的符号

取数域 $k$、含 $2,\infty$ 及分歧素数的有限处集 $S$（按原稿 II 选取有理处，$w$ 遍历其上各 $k$ 的处），令 $M$ 为有限连续 $G_{k,S}$ 模，阶的素因子在 $S$。给定分解群识别后，全局到局部的连续余链映射记 $\operatorname{loc}:C^\bullet\to L^\bullet$，其中 $L^\bullet=\bigoplus_{w\mid S}C^\bullet(G_{k_w},M)$。实处亦采用普通余链，尤其不能擅自改用修正 Tate 余链。

定义 fiber

$$
F^j=C^j\oplus L^{j-1},\qquad
d_F(x,y)=(d_Cx,\operatorname{loc}x-d_Ly).
$$

**命题 15.1。** $d_F^2=0$，且有短正合复形列 $0\to L^\bullet[-1]\to F^\bullet\to C^\bullet\to0$。

**证明。** 第二分量的再微分为 $\operatorname{loc}(d_Cx)-d_L(\operatorname{loc}x-d_Ly)=0$，第一分量同样为零。左嵌入 $y\mapsto(0,y)$ 使用移位复形的负微分，右投影取 $x$；各次数正合，故为短正合复形列。证毕。

其长正合列在 $H^1(C)\to H^1(L)\to H^2(F)$ 处给出：局部类能来自全局类恰当且仅当边界为零。该测试依赖真实箭头，不能仅由三个群的阶决定。

## 15.2 同时右平移与有限标签

原稿 II 取同质 cochain $f(g_0,\ldots,g_j)$，采用右协变约定
$f((g_i h))=h^{-1} f((g_i))$。选中心 $s$，相对标签 $g_i g_s^{-1}$ 不依赖共同右平移，而 $g_s f((g_i))$ 也不依赖所选代表：将所有 $g_i$ 右乘 $h$ 后，前因子变成 $g_sh$，后因子变成 $h^{-1}f$，抵消。有限连续系数与连续余链可在相应有限商计算。局部场景再标记一个处的平移，限制到分解群。

## 15.3 两种比较不能混淆

**外部输入（原稿 II，Theorem Derived localization and compact comparison，标签 main:cc）。** 在正矩形中取 $r$ 个 active axes。对固定 $M$，评价映射

$$
W_D(H_c^j(k,S;M))\longrightarrow R_c^j(k,S;M)
$$

在 $0\le j<r$ 为同构，$j=r$ 为单态；若 $M\ne0$，在 $j=r$ 不满。允许额外的有限系数和每个系数素数的一层有限分圆扩张时，两个 active axes 足以恢复普通全局到各局部余链映射的整个导出图，保留自然连接映射；导出对象识别非典范。这后一结论不可从前一结论中删除辅助系数得到。

一个最直接的应用是取 $r=2$。用 degree 1 的同构与 degree 2 的单态，可检测局部度一类的全局来源。即使算术端的 degree 2 有额外类，单态仍保证对原边界类的零判定正确。

## 练习

<div data-mb-exercise="sac-15-01">

**练习 15.1。** 对于 $d_C=d_L=0$ 的单次模型 $C^0=k,L^0=k$ 且 loc 为恒等，求 fiber 的同调。

</div>

<div data-mb-exercise="sac-15-02">

**练习 15.2。** 若把 fiber 第二分量写成 $\operatorname{loc}x+d_Ly$，计算再微分。

</div>

<div data-mb-exercise="sac-15-03">

**练习 15.3。** 若固定系数、$r=2$，哪些直接比较次数保证同构？

</div>

<div data-mb-exercise="sac-15-04">

**练习 15.4。** 设 $C^1=k^2,L^1=k$，微分均零，比较限制映射为零和为满射时局部类能否提升。

</div>
