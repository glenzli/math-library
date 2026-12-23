# 第十六章　用归一化积分平均：Hopf 版 Maschke 定理

对有限群表示，如果群阶在底域里可逆，可以把一个普通投影按全群平均，得到与群作用相容的投影。一般 Hopf 代数也有积分，但“有一条积分线”还不够：必须能把余单位的值归一化成 $1$，平均才会在原来的子模上恢复恒等。本章把这个条件精确地等价于有限维代数的半单性，并计算一个积分无法归一化的四维例子。

## 16.1　先把归一化条件认清

设 $H$ 为有限维 Hopf 代数。称 $\Lambda\in I_\ell(H)$ **归一化**，若 $\varepsilon(\Lambda)=1$。由[第十五章](15_finite_hopf_integrals_and_frobenius_pairing.md)，左积分线非零且一维，但余单位在这条线上可能恒为零。若有归一化的 $\Lambda$，则它实际上也是右积分：对任意 $h$，$\Lambda h$ 仍为左积分，故为 $\Lambda$ 的某个倍数；施加 $\varepsilon$ 得倍数为 $\varepsilon(h)$。特别 $\Lambda^2=\Lambda$。所以存在归一化积分时，左右线重合；没有归一化时不能这样推出。

下面的恒等式是群平均中“换一个求和变量”的代数版本。若 $\Lambda$ 是左积分，无须假设已归一化，对每个 $h\in H$ 有
$$
\sum h\Lambda_{(1)}\otimes S(\Lambda_{(2)})
=\sum \Lambda_{(1)}\otimes S(\Lambda_{(2)})h .
\tag{16.1}
$$
为证它，用 $\sum h_{(1)}\otimes S(h_{(2)})h_{(3)}=h\otimes1$ 改写左侧为
$$
\begin{aligned}
\sum h_{(1)}\Lambda_{(1)}
 \otimes S(\Lambda_{(2)})S(h_{(2)})h_{(3)}
&=\sum (h_{(1)}\Lambda)_{(1)}
 \otimes S((h_{(1)}\Lambda)_{(2)})h_{(2)}\\
&=\sum \varepsilon(h_{(1)})\Lambda_{(1)}
 \otimes S(\Lambda_{(2)})h_{(2)} .
\end{aligned}
$$
第一步用余乘保乘及反极反乘，第二步才用 $h_{(1)}\Lambda=\varepsilon(h_{(1)})\Lambda$，最后由余单位化成右侧。这里不需要 $H$ 交换或余交换。

## 16.2　从线性投影得到模投影

**定理 16.1（Hopf 版 Maschke）。** 有限维 Hopf 代数 $H$ 半单，当且仅当存在归一化左积分。

**证明。** 先设 $\Lambda$ 归一化。令 $W$ 为有限维左模 $V$ 的子模，选任一 $k$-线性投影 $f:V\to W$，意即 $f$ 在 $W$ 上为恒等。定义
$$
P(v)=\sum \Lambda_{(1)}\cdot f(S(\Lambda_{(2)})\cdot v).
\tag{16.2}
$$
值仍在 $W$ 中，因为 $f$ 取值于 $W$ 且 $W$ 对作用封闭。式 (16.1) 逐项施加双线性运算 $(a,b)\mapsto a\cdot f(b\cdot v)$，便得到 $h\cdot P(v)=P(h\cdot v)$，所以 $P$ 是模同态。若 $w\in W$，$S(\Lambda_{(2)})$ 的作用仍在 $W$ 内，于是 $f$ 可以去掉，得
$$
P(w)=\sum\Lambda_{(1)}S(\Lambda_{(2)})\cdot w
     =\varepsilon(\Lambda)w=w .
$$
这时 $V=W\oplus\ker P$ 是模直和。有限维模中的子模因而都能分裂，对维数归纳得到每个有限维模都半单，特别是左正则模半单。

反过来若 $H$ 半单，其增广映射 $\varepsilon:H\to k$ 是左模满射，其中 $k$ 上的作用为 $h\cdot c=\varepsilon(h)c$。其核在正则模中有模补空间，故存在 $H$-线性截面 $s:k\to H$。令 $\Lambda=s(1)$，有 $\varepsilon(\Lambda)=1$，且 $h\Lambda=s(h\cdot1)=\varepsilon(h)\Lambda$，因此是归一化左积分。

对有限群代数，(16.2) 就是用 $\Lambda=|G|^{-1}\sum_g g$ 的经典平均。因此 $kG$ 半单恰当 $|G|$ 在 $k$ 中非零。反过来看对偶 $k^G$，$\delta_e$ 在任意特征都能归一化；这也和 $k^G$ 是 $|G|$ 个 $k$ 的直积一致。有限维保证积分存在，但并不保证取对偶保持半单性。有关经典积分判定可参阅 [Andrew Baker，Hopf 代数讲义，定理 5.21](https://www.maths.gla.ac.uk/~ajb/SMSTC/HopfAlgebrasNotes.pdf#page=75)。

## 16.3　一个左右积分线不同的四维例子

这个例子通常称为 Sweedler 的四维 Hopf 代数。取 $\operatorname{char}k\ne2$。令 $H_4$ 的代数由 $g,x$ 生成，满足
$$
g^2=1,\qquad x^2=0,\qquad gx=-xg.
$$
它确有基 $1,g,x,gx$：关系把每个字排成 $x^j g^i$、$i,j\in\{0,1\}$ 的线性组合；在以四个这类符号为基的空间上，可定义
$$
(x^j g^i)(x^r g^t)=(-1)^{ir}x^{j+r}g^{i+t}
$$
其中 $g$ 的指数按模 $2$ 读取，若 $j+r\ge2$ 则乘积为零。三项相乘时，若三个 $x$ 指数之和至少 $2$，两种次序同为零；否则符号由每次将一个 $g$ 跨过一个 $x$ 产生，两个括号给出同一乘积。这个四维实现满足全部关系，并表明四个基元独立。

定义
$$
\begin{gathered}
\Delta(g)=g\otimes g,\qquad \Delta(x)=x\otimes1+g\otimes x,\qquad
\varepsilon(g)=1,\quad\varepsilon(x)=0,\\
S(g)=g,\qquad S(x)=-gx .
\end{gathered}
$$
检查这些式子给 Hopf 结构：$\Delta(g)^2=1\otimes1$，$\Delta(x)^2$ 的交叉项为 $(xg+gx)\otimes x=0$，且 $\Delta(g)\Delta(x)=-\Delta(x)\Delta(g)$，所以 $\Delta$ 下传为代数同态；$\varepsilon$ 也满足关系。两边的迭代余乘在 $x$ 上都给 $x\otimes1\otimes1+g\otimes x\otimes1+g\otimes g\otimes x$，在 $g$ 上同样一致，余单位公式直接在生成元读出。规定 $S$ 反转乘法后也满足关系（例如 $(-gx)^2=0$，且 $g(-gx)+(-gx)g=0$），所以良定义。反极等式在 $g$ 上就是 $g^2=1$，在 $x$ 上分别是 $S(x)+S(g)x=0$ 与 $x+gS(x)=0$。若等式成立于 $a,b$，把 $\Delta(ab)$ 展开，并用 $S(ab)=S(b)S(a)$，可在其中先消掉 $a$ 或 $b$ 的两槽，得到 $\varepsilon(a)\varepsilon(b)1$。因此生成元处的检查扩到单词，再由线性性扩到全代数。

取
$$
\Lambda_\ell=(1+g)x,\qquad \Lambda_r=(1-g)x .
$$
左乘 $g$ 固定 $\Lambda_\ell$、左乘 $x$ 杀死它；右乘 $g$ 固定 $\Lambda_r$、右乘 $x$ 杀死它。因 $g,x$ 生成，它们分别是非零左积分和右积分，由第十五章各自张成积分线。两线不同，因为 $\operatorname{char}k\ne2$ 且 $x,gx$ 独立。$\varepsilon(\Lambda_\ell)=0$，于是无法归一化，定理 16.1 说明 $H_4$ 不半单。与此同时，第十五章仍保证它有 Frobenius 配对。这个例子把“积分存在”“积分左右一致”“积分可归一化”与“存在非退化配对”几件事分开了。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 将 (16.2) 在 $H=kG$、$|G|\ne0$ 于 $k$ 中的情形写成按群元素取均值的公式；直接用重新编号证明它与群作用相容。若 $|G|=0$ 于 $k$ 中，不借助群代数分类说明为何不能归一化积分和。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 对 $H=k^G$ 及其左模 $V$，用点函数 $\delta_g$ 写出 (16.2) 的平均公式，并证明它在每个 $V_g=\delta_gV$ 上给出的正是把 $f$ 限到该分量、再投回该分量的结果。公式为何在特征整除 $|G|$ 时也可用？

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 对 $H_4$，在 $V=k u\oplus k v$ 上令 $gu=u,gv=-v,xu=v,xv=0$。验证它确是左模，并证明其子模 $kv$ 没有模补空间。此证与积分判定的结论一致吗？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 在 $H_4$ 中直接计算 $S(\Lambda_\ell)$、$S(\Lambda_r)$ 与 $S^2(g),S^2(x)$，说明反极对左右积分线的作用，不要假设 $S^2$ 在整个代数上是恒等。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 设 $k$ 的特征是素数 $p$。对第十五章练习 15.3 的 $k[x]/(x^p)$（$x$ 本原）及其对偶，分别用积分余单位判定其是否半单，并与 $k^G$ 在特征整除 $|G|$ 时的情形比较。

</div>
