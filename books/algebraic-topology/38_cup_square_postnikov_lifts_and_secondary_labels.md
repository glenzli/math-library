# 第三十八章　杯平方 Postnikov 模型与提升类的分类

对于以杯平方作为上同调障碍的两阶段 Postnikov 模型，杯平方消失是提升存在的充要条件。本章利用 $X\times S^1$ 上的杯积计算确定底映射回路的传递子群，进而计算非空提升同伦类的集合。

## 38.1　底映射回路与圆方向上同调分量

先取整系数，令 $K=K(\mathbb Z,2)$，$U\in Z^2(K;\mathbb Z)$ 是代表恒等映射的普遍余循环。取 $k=U\smile U$、$T=T_k$。固定底映射 $f:X\to K$，令 $a=[f^*U]$。由 (37.1)，提升存在当且仅当
$$
 a\smile a=0\qquad\text{于 }H^4(X;\mathbb Z).
\tag{38.1}
$$

令 $C=\Delta^1/\partial\Delta^1$ 是有一个顶点和一条非退化边的单纯圆，$e$ 是其一维链基，$\sigma\in H^1(C;\mathbb Z)$ 用 $\sigma(e)=1$ 归一。一个两端均为 $f$ 的 $F:X\times\Delta^1\to K$，在两端识别后诱导 $\overline F:X\times C\to K$；由于两端限制严格相等，该映射可经逐单纯形的商下降。设 $z=[\overline F^*U]$。由于 $N_*(C)$ 仅在零次和一次各有一个生成元且微分为零，Eilenberg–Zilber 给直接分解
$$
 H^r(X\times C;\mathbb Z)=
 \bigl(H^r(X;\mathbb Z)\times1\bigr)\ \oplus\
 \bigl(H^{r-1}(X;\mathbb Z)\times\sigma\bigr).
$$
这里 $\alpha\times\beta=\mathrm{pr}_X^*\alpha\smile\mathrm{pr}_C^*\beta$。具体地，$N_*(C)$ 是分别在次数零和一的两个自由秩一链复形之直和，各微分为零。因此 $N_*(X)\otimes N_*(C)$ 在次数 $r$ 是 $N_r(X)\oplus N_{r-1}(X)$，其两分量的微分均由 $N_*(X)$ 的微分给出。取整数系数上链即得 $C^r(X;\mathbb Z)\oplus C^{r-1}(X;\mathbb Z)$，余边界分别作用在两项上。第三十四章的链同伦等价对偶后仍给链同伦等价，因此得到所列上同调直和。这不是借助一般上同调的 Künneth 张量公式。杯积的前后面公式表明上述外积上链就是对 Alexander–Whitney 相应双次数分量的求值；由 $AS=1$，在洗牌 $\mathrm{sh}(c\otimes e)$ 上恰读取第二分量的系数。因此该分解不要求 $X$ 的上同调无挠。后面所用外积乘法的符号公式来自拉回的乘法自然性与第三十四章的分次交换律：将第二因子的第一个类交换至第一因子的第二个类之后，其余因子顺序保持不变。

因此 $z=a\times1+\xi\times\sigma$，其中 $\xi\in H^1(X;\mathbb Z)$。反过来，对任何 $\xi$ 取该上同调类的余循环代表；其限制于 $X\times *$ 与 $f^*U$ 之差是一个余边界，利用投影拉回的原像上链修正该代表，即可使限制在链层恰为 $f^*U$。第三十五章的余循环表示由此得到一个严格限制为 $f$ 的 $\overline F$，故每个 $\xi$ 都由相应底映射回路实现。

## 38.2　杯平方模型的回路传递子群

**定理 38.1（杯平方模型的提升标签）。** 若 (38.1) 成立，底类 $a$ 上的提升同伦类是下列群的挠子：
$$
 H^3(X;\mathbb Z)\Big/\{2a\smile\xi:\xi\in H^1(X;\mathbb Z)\}.
\tag{38.2}
$$

**证明。** 回路的 $k$ 拉回来自 $\overline F^* k$，其类是 $z^2$。外积乘法带符号：
$$
 (\alpha\times\beta)\smile(\gamma\times\eta)
 =(-1)^{|\beta||\gamma|}
   (\alpha\smile\gamma)\times(\beta\smile\eta).
$$
在此处两个交叉项都是 $(a\smile\xi)\times\sigma$，因为 $a$ 是偶次；而 $(\xi\times\sigma)^2=0$，因为 $\sigma^2=0$。故
$$
 z^2=(a\smile a)\times1+2(a\smile\xi)\times\sigma .
$$
参照第三十五章，棱柱 $P(c)$ 在认同首尾后成为 $(-1)^{|c|}\mathrm{sh}(c\otimes e)$。故三次传递类等于圆方向分量的相反数，即 $-2a\smile\xi$。如果换棱柱取向，整体符号相应改变；子群不变。因为每个 $\xi$ 均可实现，(37.4) 的商就是 (38.2)。$\square$

二来自杯平方的两个交叉项。非空纤维具有商群挠子结构，只有选择一个提升作为原点，才能将其与商群识别；更换原点对应整体平移。

## 38.3　典型空间的提升分类

**例 38.2（圆与二球面的积）。** 在 $S^2\times S^1$ 上，取 $\alpha$ 为球面类、$s$ 为圆类的拉回。任意底类 $a=p\alpha$ 都有平方零，且 $H^3$ 由 $\alpha\smile s$ 生成。回路位移是 $2p\mathbb Z$，所以 $p$ 非零时有 $2|p|$ 个提升类，标签取 $\mathbb Z/(2p)\mathbb Z$；$p=0$ 时没有位移，仍是整数挠子。若仅考虑固定底映射的挠子，则在 $p\ne0$ 将错误地得到无限多个同伦类。

**例 38.3（两个二球面的直积）。** 在 $S^2\times S^2$ 以 $\alpha,\beta$ 表示两因子的类，$a=p\alpha+q\beta$ 的平方为 $2pq\,\alpha\smile\beta$。因此 $pq\ne0$ 时不存在提升；当 $pq=0$ 时有提升且同伦类唯一，因为 $H^3=0$。在此例中仅需判定提升存在性，不存在不同提升之间的回路识别问题。

上述结论适用于映入给定的显式两阶段总空间 $T$ 的同伦类。即使它与另一空间的低次同伦群同构，也不能据此断言相应高维映射类相同。

## 习题

[查看本章题解](SOLUTIONS.md#第三十八章)

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 对 $X=S^2\vee S^3$，按底类计算 $[X,T]$ 的纤维，并说明其中不同的整数标签是否能由非恒定底映射回路识别。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 对 $S^2\times S^1$，分别取 $p=0,3,-3$。在选定初始提升后，举出一对固定底映射时不等价、但在 $p=3$ 纤维中等价的整数标签，并比较 $p=-3$。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 对三维环面，记 $e_1,e_2,e_3$ 为整数一次生成元，取 $a=pe_1e_2+qe_1e_3+re_2e_3$。按 $(p,q,r)$ 确定提升纤维对应的群。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 对复射影平面 $\mathbb{CP}^2$，判定哪些底类可以提升，并计算每个非空纤维的类数。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 改用 $A=B=\mathbb F_2$ 的相同两阶段构造与杯平方类。证明所有回路的传递均为零，并求 $S^2\times S^2$ 上各底类的提升情况。

</div>
