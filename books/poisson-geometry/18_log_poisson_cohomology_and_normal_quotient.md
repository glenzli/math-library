# 第十八章　允许多向量穿过奇异层，为什么不会多出上同调

对数辛形式已经把法向分母收到特殊的切基底里，但普通 Poisson 上同调并不会自动遵守这套基底：它允许一个向量场在奇异层上直接伸出一截法向。这个多出的自由度会不会成为新的上同调？本章不先猜结论，而是将两套复形相减，只留下法向差额。局部 Darboux 形使其微分包含沿一条切向的楔积；用余留一形式收缩，便能把这套额外数据逐个抵消。

## 18.1 从普通多向量中筛出 $b$ 多向量

设 $\pi$ 是无边界流形 $M$ 上的对数辛 Poisson 张量，奇异超曲面为 $Z$。用 Schouten 括号的约定 $[X,f]=X(f)$，令
$$
D U=-[\pi,U],\qquad C^j=\Gamma(\wedge^j TM).
$$
于是 $D f=X_f$，$D X=\mathcal L_X\pi$，同第九章一致。Schouten 的分次 Jacobi 恒等式给 $D^2=0$，因 $[\pi,\pi]=0$；$D$ 是外积的次数一导子，因而上同调 $H_\pi^\bullet$ 继承分次外积。

令 $C_b^j$ 为 $\Gamma(\wedge^j T_bM)$ 经自然映射所给的子空间。它作为截面空间嵌入 $C^j$，因为在稠密的 $M\setminus Z$ 上自然映射是同构；不能以此断言在 $Z$ 的单个纤维上也单射。局部写
$$
U=\partial_x\wedge A+B
$$
时，$A,B$ 只含水平坐标向量场。$U$ 属于 $C_b^j$ 当且仅当 $A|_{x=0}=0$，因为此时各系数可除以 $x$。第十六章给出 $\pi$ 自身是 $b$ 多向量。切于 $Z$ 的向量场相括仍切于 $Z$，函数乘法与外积也保持这项条件；由 Schouten 括号的导子规则，$D$ 保持 $C_b^\bullet$，所以它是子复形。

记 $\nu_Z=TM|_Z/TZ$ 为法线丛。限制到 $Z$ 再除去 $\wedge^j TZ$，得到商空间
$$
Q^j=C^j/C_b^j\cong \Gamma(\nu_Z\otimes\wedge^{j-1}TZ).
$$
具体地，将 $\partial_x\wedge A$ 的法向因子改为 $\overline{\partial_x}\in\nu_Z$，留下 $\overline{\partial_x}\otimes A(0)$，而抹掉 $B(0)$。这一定义内在：更换法向代表只会给外积添加纯切向项；不同法向模坐标的伸缩已由线丛 $\nu_Z$ 纳入。给定商截面可在每张坐标图中取一个光滑普通多向量延拓，借配分单位拼起来。$Z$ 是顶幂零截面在 $M$ 上的闭原像，图外可取零，故每个商截面都有全局提升。在 $j=0$ 时商为零。记商微分为 $\delta$。

## 18.2 余留收缩给法向商一个显式同伦

在第十六章的局部 Darboux 坐标中，令 $T=\partial_\theta$，
$$
\pi=x\partial_x\wedge T+\pi_L,\qquad
\pi_L=\sum_a\partial_{q_a}\wedge\partial_{p_a}.
$$
则 $D\partial_x=\mathcal L_{\partial_x}\pi=\partial_x\wedge T$。若 $A$ 只含水平向量，则 $(D A)|_Z=-[\pi_L,A(0)]$：来自 $x\partial_x\wedge T$ 的项要么含因子 $x$，要么让某个水平向量对 $x$ 求导而为零。以 $D_L=-[\pi_L,\cdot]$ 记这个叶向算子，用分次导子规则得到
$$
D(\partial_x\wedge A)=D\partial_x\wedge A-\partial_x\wedge DA,
\qquad
\delta(\overline{\partial_x}\otimes a)=
\overline{\partial_x}\otimes(T\wedge a-D_L a).
$$
这里减号重要：普通多向量的法向因子放在第一个位置。

**命题 18.1（法向商无上同调）。** 令 $\alpha$ 为第十六章的全局余留一形式。定义 $h=\mathrm{id}_{\nu_Z}\otimes\iota_\alpha$。则 $h:Q^j\to Q^{j-1}$ 满足 $\delta h+h\delta=\mathrm{id}$。

**证明。** $h$ 在叶向外代数上收缩，因此与法线丛有没有全局生成元无关。局部 $\alpha=d\theta$，$\alpha(T)=1$。于是 $\iota_\alpha(T\wedge a)+T\wedge\iota_\alpha(a)=a$。另一方面，$D_L$ 与 $\iota_\alpha$ 都是奇次数导子；其反交换子是次数零导子。对函数 $f$，$\iota_\alpha D_L f=0$，因为 $D_L f$ 完全沿 $(q_a,p_a)$ 方向。对所有恒定坐标向量场，$D_L$ 给零，而 $\iota_\alpha$ 只给常数，故反交换子也为零。函数与坐标向量生成全部局部外代数，所以 $\iota_\alpha D_L+D_L\iota_\alpha=0$。代入商公式即得 $\delta h+h\delta=\mathrm{id}$。这个等式是全局定义算子的局部等式，因此相容地在整个 $Z$ 上成立。

**推论 18.2（删掉法向自由度不改上同调）。** 包含 $C_b^\bullet\hookrightarrow C^\bullet$ 诱导同构。

**证明。** 对 $D U=0$，其商像 $\bar U$ 满足 $\delta\bar U=0$，故 $\bar U=\delta h\bar U$。将 $h\bar U$ 提升成 $V$，就有 $U-DV\in C_b^\bullet$，且不改变原上同调类。这给满射。若 $C_b^\bullet$ 中的闭元素 $U$ 等于普通复形的 $D V$，则 $\delta\bar V=0$。按同样方法从 $V$ 减掉一个 $D$ 恰当项，可以让 $V$ 也落入 $C_b^\bullet$，而 $DV$ 不变，这给单射。次数不足时用零空间的约定即可。

## 18.3 对偶变换接上上一章的余留公式

令 $\mathcal P$ 将一形式用 $\pi^\sharp$ 送到向量场，约定 $(\pi^\sharp\lambda)(g)=\pi(\lambda,dg)$。把它按外积延展，并在次数零令其为恒等。第十六章的非退化 $b$ 对偶使
$$
\mathcal P:\Omega_b^j(M,Z)\longrightarrow C_b^j
$$
逐次是同构。在 $M\setminus Z$，$D f=\mathcal P(df)$，且 $D\mathcal P(dx^i)=D^2 x^i=0$；由于 $d,D$ 都是分次导子，这就给 $D\mathcal P=\mathcal P d$。两边都是光滑的 $b$ 复形截面，所以稠密开集的等式延到 $Z$，即 $D\mathcal P=\mathcal P d_b$。结合推论 18.2 得到外积代数同构
$$
H_\pi^\bullet(M)\cong H_b^\bullet(M,Z).
$$
如果还采用第十七章的紧致余定向领圈假设，可进一步作为分次向量空间写为
$$
H_\pi^j(M)\cong H_{\mathrm{dR}}^j(M)\oplus H_{\mathrm{dR}}^{j-1}(Z).
$$
最后这个直和是上同调群的分解，不能不检查就给它逐分量的乘法。对数辛比较的原始背景见 [Guillemin、Miranda 与 Pires](https://arxiv.org/abs/1206.2020)。

## 18.4 习题

<div data-mb-exercise="ch18-ex01">

在坐标区 $Z=\{x=0\}$，写 $U=\partial_x\wedge A+B$。把 $\partial_x$ 的提升改成 $\partial_x+W$，其中 $W$ 水平。直接证明商像不变，并写出商为零时怎样将 $U$ 写成 $b$ 多向量。

</div>

<div data-mb-exercise="ch18-ex02">

在二维模型 $\pi=x\partial_x\wedge\partial_\theta$ 中，直接算 $D(f(\theta)\partial_x)$。再证明任何 Poisson 向量场在 $Z$ 上都没有法向分量。

</div>

<div data-mb-exercise="ch18-ex03">

在四维 Darboux 模型 $\pi=x\partial_x\wedge\partial_\theta+\partial_q\wedge\partial_p$ 中，令 $U=\partial_x\wedge\partial_\theta\wedge\partial_q$。证明 $U$ 闭且虽不属于 $C_b^3$，却是普通复形的恰当项；给显式原像。

</div>

<div data-mb-exercise="ch18-ex04">

在圆柱 $I\times S^1$ 上用 $\pi=x\partial_x\wedge\partial_\theta$。将 $dx/x$、$d\theta$ 及其外积用 $\mathcal P$ 写成 Poisson 多向量。说明为什么该两条一阶类和一条二阶类分别非零。

</div>

<div data-mb-exercise="ch18-ex05">

改用 $\pi=x^2\partial_x\wedge\partial_\theta$。证明 $\partial_x\wedge\partial_\theta$ 的二阶 Poisson 类无法用 $b$ 双向量代表，并指出命题 18.1 的局部商同伦在哪一步失效。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
