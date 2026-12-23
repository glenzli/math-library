# 第十七章　Taft 代数的余乘、反极与 Frobenius 配对

四维 Sweedler 代数的两个生成元交换时要变号。把这个负号换成三次本原单位根后，仍希望一个生成元绕三步回到原地、另一个作用三次变为零，但仅写下关系并不能保证余乘仍然存在。关键的一步是检查余乘中的两个非交换加项：它们的三次方展开时，混合项恰好相消。这里把这项观察推广到任意阶的本原单位根，再逐项算出左右积分和配对的非对称性，指出它们各自来自哪一个交换因子。

## 17.1　先给每个元素找一组不重复的坐标

设 $k$ 是域，$n\ge2$，$\zeta\in k$ 的乘法阶恰为 $n$。于是 $\zeta^r\ne1$ 对 $0<r<n$ 成立，且 $\operatorname{char}k$ 不整除 $n$：若正特征 $p$ 整除 $n$，则 $(\zeta^{n/p}-1)^p=\zeta^n-1=0$，与阶为 $n$ 矛盾。

取代数 $H$ 由 $g,x$ 生成，关系为
$$
g^n=1,\qquad x^n=0,\qquad gx=\zeta xg.
\tag{17.1}
$$
约定 $g$ 的指数按 $n$ 取模，$x$ 的指数不取模。形式基 $g^a x^r$（$0\le a,r<n$）上的乘法应为
$$
(g^a x^r)(g^b x^s)=
\begin{cases}
\zeta^{-rb}g^{a+b}x^{r+s},& r+s<n,\\
0,& r+s\ge n.
\end{cases}
\tag{17.2}
$$
这组形式基确给出代数：若三个 $x$ 次数的和不小于 $n$，两种加括号的方式都为零。若和小于 $n$，比较第三项 $g^c x^t$ 所给标量，第一种是 $\zeta^{-rb-(r+s)c}$，第二种是 $\zeta^{-sc-r(b+c)}$，两指数相同。$g^0x^0$ 是单位，两个基本生成元满足 (17.1)，故由生成元与关系定义的代数满射到这组形式基的空间。另一方面，关系把每个字改写为某个标准项的倍数或零，因此这些标准项也张成原代数。于是满射是同构，$\dim_k H=n^2$。截断使仅在 $x$ 次数超界时自动相乘为零；不能把它和 $g$ 的循环坐标混写。

## 17.2　混合项为什么会消失

**引理 17.1（根处的非交换二项式）。** 若 $B A=\zeta A B$，则 $(A+B)^n=A^n+B^n$。

**证明。** 记 $c_{m,j}$ 为展开成 $A^{m-j}B^j$ 的系数。右乘 $A+B$ 并把刚添的 $A$ 移过 $B$，给出
$$
c_{m+1,j}=\zeta^j c_{m,j}+c_{m,j-1},\qquad c_{m,0}=c_{m,m}=1.
$$
约定超出范围的系数为零。对 $0<j<m\le n$，这个递推的解为
$$
c_{m,j}=\frac{\prod_{\ell=0}^{j-1}(1-\zeta^{m-\ell})}{\prod_{\ell=1}^{j}(1-\zeta^\ell)} .
$$
分母非零。验证递推时在两项中提取共同因子，剩下
$\zeta^j(1-\zeta^{m-j+1})+(1-\zeta^j)=1-\zeta^{m+1}$；边缘 $j=0$ 或 $j=m$ 则直接只有一个纯次项。到了 $m=n$，每个混合项的分子都含 $1-\zeta^n=0$，得到结论。若 $\zeta$ 的阶比 $n$ 小，不能套用这个约分。

**命题 17.2（Taft Hopf 结构）。** 令
$$
\begin{aligned}
&\Delta(g)=g\otimes g,\qquad \Delta(x)=x\otimes 1+g\otimes x,\\
&\epsilon(g)=1,\qquad \epsilon(x)=0,\qquad
 S(g)=g^{-1},\qquad S(x)=-g^{-1}x .
\end{aligned}
\tag{17.3}
$$
这些公式定义 Hopf 代数。其反极的阶恰为 $2n$。

**证明。** 在普通张量积代数中，$A=x\otimes1$、$B=g\otimes x$ 满足 $BA=\zeta AB$，所以 $\Delta(x)^n=A^n+B^n=0$。而 $\Delta(g)^n=1\otimes1$，且 $\Delta(g)$ 与 $A,B$ 都分别满足左乘是右乘的 $\zeta$ 倍，故 $\Delta$ 保持全部关系。余单位也是代数映射。两种迭代余乘在 $x$ 上都给出 $x\otimes1\otimes1+g\otimes x\otimes1+g\otimes g\otimes x$，在 $g$ 上显然也相等；左右余单位等式同样可由生成元检查。

反向乘法的 $S$ 保持关系，因为 $S(x)S(g)=\zeta S(g)S(x)$，而 $(g^{-1}x)^n$ 是 $g^{-n}x^n$ 的倍数。两条卷积逆等式在 $g$ 上来自 $g^{-1}g=gg^{-1}=1$，在 $x$ 上分别为
$$
S(x)+S(g)x=0,\qquad x+gS(x)=0.
$$
这可推到任意字。例如对 $ab$，计算左边的 $\sum S(b_{(1)})S(a_{(1)})a_{(2)}b_{(2)}$ 时，可先对 $a$ 应用已经成立的等式，再对 $b$ 应用；右边的等式先缩去 $b$、再缩去 $a$。最后按线性扩张到全代数。因此 (17.3) 确是 Hopf 结构。

直接算得 $S^2(g)=g$，$S^2(x)=g^{-1}xg=\zeta^{-1}x$，所以 $S^2$ 的阶恰为 $n$，且 $S^{2n}=1$。唯一可能小于 $2n$ 的阶是 $n$ 且 $n$ 奇；但这时 $n\ge3$，$S^n(g)=g^{-1}\ne g$，故不可能。$n=2$ 时得到上一章的四维例子。此族及反极高阶的原始出处是 [Taft, *The Order of the Antipode of Finite-dimensional Hopf Algebra*](https://pmc.ncbi.nlm.nih.gov/articles/PMC389488/)；这里的 $x$ 取左边带一个 $g$ 的余乘约定。

## 17.3　左右积分差的不是一个常数

在 $H$ 本身取
$$
\Lambda_{\mathrm L}=\sum_{a=0}^{n-1}g^a x^{n-1},
\qquad
\Lambda_{\mathrm R}=\sum_{a=0}^{n-1}\zeta^a g^a x^{n-1}.
$$
左乘 $g$ 保持 $\Lambda_{\mathrm L}$，左乘 $x$ 使其为零；右乘 $g$ 时，$\Lambda_{\mathrm R}$ 每项因移过 $x^{n-1}$ 乘 $\zeta^{-(n-1)}=\zeta$，随后因 $g$ 指数加一恰好把系数送成下一项；右乘 $x$ 则为零。这证明它们分别是左、右积分，且第十五章给出两条积分线各一维。因为 $\Lambda_{\mathrm L}g=\zeta\Lambda_{\mathrm L}$，这里两条线不重合。双方余单位求值都为零，故第十六章的 Maschke 条件不成立，$H$ 不是半单代数。

在对偶 Hopf 代数中，设 $\lambda_{\mathrm L}$ 在基 $g x^{n-1}$ 上取值 $1$、其余为零；设 $\lambda_{\mathrm R}$ 在 $x^{n-1}$ 上取值 $1$、其余为零。在 (17.3) 展开的 $\Delta(g^a x^r)$ 中，第二因子要达到次数 $n-1$，只可能有 $r=n-1$ 且每次都选 $g\otimes x$。此项第一因子为 $g^{a+n-1}$，第二因子为 $g^a x^{n-1}$；例如对准 $\lambda_{\mathrm L}$，就有 $a=1$ 而第一因子恰为 $1$。这证明 $(\mathrm{id}\otimes\lambda_{\mathrm L})\Delta(h)=\lambda_{\mathrm L}(h)\,1$。类似地，第一因子要让 $\lambda_{\mathrm R}$ 取非零值，只能 $a=0,r=n-1$ 且全选 $x\otimes1$，于是 $(\lambda_{\mathrm R}\otimes\mathrm{id})\Delta(h)=\lambda_{\mathrm R}(h)\,1$。按卷积的左右定义，前者是左积分，后者是右积分；求和时哪个因子被读数决定了积分的朝向。

## 17.4　非退化不等于对称

**命题 17.3（Nakayama 自同构与非对称性）。** 令 $\lambda=\lambda_{\mathrm L}$。双线性型 $(a,b)\mapsto\lambda(ab)$ 非退化。满足 $\lambda(ab)=\lambda(b\,\nu(a))$ 的自同构为
$$
\nu(g)=\zeta^{-1}g,\qquad \nu(x)=\zeta^{-1}x .
\tag{17.4}
$$
这个代数不存在由任何线性泛函构造的对称非退化型 $(a,b)\mapsto\varphi(ab)$。

**证明。** 对每个 $g^a x^r$，唯一与它配出非零值的右基元为 $g^{1-a}x^{n-1-r}$，其系数由 (17.2) 给出非零幂。右基也被逐一遍历，故矩阵为置换矩阵乘可逆对角矩阵，非退化。

对生成元 $g$，$\lambda(g\,g^a x^r)$ 只在 $a=0,r=n-1$ 非零，取值 $1$，而 $\lambda(g^a x^r g)=\zeta$；所以应在右侧将 $g$ 乘 $\zeta^{-1}$。对 $x$，$\lambda(x\,g^a x^r)$ 只在 $a=1,r=n-2$ 非零，值为 $\zeta^{-1}$，对着 $\lambda(g^a x^r x)=1$。用 (17.4) 定义的生成元变换保留关系且可逆。若两项 $a,a'$ 已有恒等式，那么 $\lambda(aa'b)=\lambda(a'b\,\nu(a))=\lambda(b\,\nu(a)\nu(a'))$，故恒等式延拓到全代数。非退化性保证这样的变换唯一，这也说明这里的约定没有把 $\nu$ 和 $\nu^{-1}$ 混用。

最后，若 $\varphi(ab)=\varphi(ba)$ 对所有 $a,b$ 成立，则 $\varphi$ 在共轭下不变。由 $g(g^a x^r)g^{-1}=\zeta^r g^a x^r$，得到 $\varphi$ 在每个 $r>0$ 的基元上为零，于是它在非零双边理想 $(x)$ 上为零。任一该理想中的非零元素和任何另一个元素相乘仍在理想中，必落入这个型的根基，矛盾。可见非对称性并不是因为刚才碰巧选了一个不对称的泛函。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 取 $n=3$，分别计算 $(g^2x)(gx)$、$(gx)(g^2x)$，并以第一因子中的 $g$ 在 $x$ 前的方式写出 $\Delta(x^2)$。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 求 $S^{2m}(g^a x^r)$ 的公式。再取 $n=4$，给出一个 $S^4$ 不固定的元素，说明为何 $S^8$ 却固定所有元素。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 取 $n=3$，逐项列出 $\Lambda_{\mathrm L},\Lambda_{\mathrm R}$。计算 $\Lambda_{\mathrm L}g$ 与 $g\Lambda_{\mathrm R}$，比较它们各自在哪个乘法方向上保持不变，并解释是否能归一化成余单位取值 $1$ 的积分。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 将命题 17.3 的泛函换成 $\lambda_{\mathrm R}$。按同一个定义 $\lambda_{\mathrm R}(ab)=\lambda_{\mathrm R}(b\nu_{\mathrm R}(a))$ 计算 $\nu_{\mathrm R}(g),\nu_{\mathrm R}(x)$。这个变化是否使新的配对对称？

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 用 $x$ 次数分解证明群状元恰是各个 $g^a$。再固定 $0\le a<n$，求满足 $\Delta(y)=y\otimes1+g^a\otimes y$ 的全部 $y$。提示：在 $x$ 次数介于 $2$ 与 $n-1$ 时，检查余乘中第二因子恰为一次的那一项。

</div>
