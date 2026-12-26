# 习题解答

## 第一章　把群的乘法延伸到绝对可和系数

<div data-mb-solution="sol-involutive-banach-01-01" data-mb-for="involutive-banach-01-01">

**1.1** 加法群上的对合把 $\delta_j$ 送到 $\delta_{-j}$，所以 $a^*=\delta_0+\delta_{-1}$，其范数为 $2$。由 $\delta_j*\delta_k=\delta_{j+k}$，

$$
a^**a=(\delta_0+\delta_{-1})*(\delta_0+\delta_1)
=2\delta_0+\delta_{-1}+\delta_1.
$$

它的范数为 $4$。取对合时 $\delta_{-1}$ 与 $\delta_1$ 互换，而 $\delta_0$ 系数为实数，故整个元素自伴。

</div>

<div data-mb-solution="sol-involutive-banach-01-02" data-mb-for="involutive-banach-01-02">

**1.2** 代入 $u=1$ 或 $u=-1$ 都保持 $u^2=1$，因此两个坐标分别保持乘法且把单位送到一。对合固定 $1,u$ 并对系数取共轭，所以也逐坐标保持对合。任给坐标 $(p,q)$，取 $\alpha=(p+q)/2$、$\beta=(p-q)/2$，得到唯一逆像。因此这是含幺对合代数同构。

左正则表示在两个正交方向上的系数恰为 $\alpha+\beta$、$\alpha-\beta$，所以

$$
\|\pi(a)\|=\max\{|\alpha+\beta|,|\alpha-\beta|\}.
$$

此最大值的平方是 $|\alpha|^2+|\beta|^2+2|\operatorname{Re}(\alpha\overline\beta)|$。与 $(|\alpha|+|\beta|)^2$ 比较可知，范数相等当且仅当 $\alpha\overline\beta$ 为实数，这也包括任一系数为零的情形。

</div>

<div data-mb-solution="sol-involutive-banach-01-03" data-mb-for="involutive-banach-01-03">

**1.3** 写 $v=r\delta_g$。因 $\|v\|_1=|r|<1$，级数 $\sum_{n\geq0}v^n=\sum_{n\geq0}r^n\delta_{g^n}$ 按范数绝对收敛。部分和与 $1-v$ 左乘或右乘都等于 $1-v^{N+1}$，后者趋于 $1$，所以级数给出双侧逆。若 $g$ 的阶无限，各个 $g^n$ 互异，故范数恰为 $\sum_{n\geq0}|r|^n=(1-|r|)^{-1}$。

若 $g$ 的阶为 $m$，则 $v^m=r^m1$，而 $1-r^m\ne0$。用前 $m$ 项求和公式得

$$
(1-r\delta_g)^{-1}=\frac{1}{1-r^m}\sum_{n=0}^{m-1}r^n\delta_{g^n}.
$$

</div>

<div data-mb-solution="sol-involutive-banach-01-04" data-mb-for="involutive-banach-01-04">

**1.4** 按右到左复合，$(12)(23)=(123)$ 而 $(23)(12)=(132)$，故两项分别为 $\delta_{(123)}$ 和 $\delta_{(132)}$，它们不相等。对合将群元素换成其逆，而 $(123)^{-1}=(132)$，故第一项的对合恰为第二项。也可从乘积反序看出这点，因为两个换位各等于自己的逆元。

</div>

<div data-mb-solution="sol-involutive-banach-01-05" data-mb-for="involutive-banach-01-05">

**1.5** 由同态性质，$U_e=I$、$U_gU_h=\Phi(\delta_{gh})=U_{gh}$。又 $U_g^*=\Phi(\delta_g^*)=\Phi(\delta_{g^{-1}})=U_{g^{-1}}$，所以 $U_g$ 是酉算子。对有限支撑的 $a$，线性给 $\Phi(a)=\sum_g a(g)U_g$，与命题 1.3 的表示相同。由有限支撑函数在 $\ell^1(G)$ 中稠密，且两个表示都连续，它们在整个代数上相同。

</div>

## 第二章　怎样从正读数构造内积和表示

<div data-mb-solution="sol-involutive-banach-02-01" data-mb-for="involutive-banach-02-01">

**2.1** 推论 2.4 给 $\|\varphi\|=\varphi(1)$，所以 $\varphi(1)=0$ 时泛函恒为零。若 $\varphi(x^*x)=0$，则 $B_\varphi(x,x)=0$。对任意 $b\in A$，由命题 2.2，$|B_\varphi(x,b^*)|^2\leq B_\varphi(x,x)B_\varphi(b^*,b^*)=0$。而 $B_\varphi(x,b^*)=\varphi(bx)$，故后者为零。

</div>

<div data-mb-solution="sol-involutive-banach-02-02" data-mb-for="involutive-banach-02-02">

**2.2** 由 $u^*=u$、$u^2=1$，$e_\pm$ 都自伴且平方等于自身，所以 $e_\pm=e_\pm^*e_\pm$。正性给 $\varphi(e_\pm)\geq0$，且因 $e_++e_-=1$，这两个读数之和为 $1$。取 $t=\varphi(e_+)$，则 $\varphi(e_-)=1-t$。分解

$$
\alpha1+\beta u=(\alpha+\beta)e_++(\alpha-\beta)e_-,
$$

即得 $\varphi=\varphi_t$。$t$ 由 $\varphi(e_+)$ 唯一确定，而第 2.4 节已经核验每个这样的 $\varphi_t$ 都正且归一化。

</div>

<div data-mb-solution="sol-involutive-banach-02-03" data-mb-for="involutive-banach-02-03">

**2.3** 线性泛函 $\varphi(a)=a(e)$ 满足 $\varphi(\delta_e)=1$，且

$$
\varphi(a^**a)=\sum_{h\in G}\overline{a(h^{-1})}a(h^{-1})
=\sum_{g\in G}|a(g)|^2\geq0 .
$$

因此它正且归一化。广义配对为 $B_\varphi(a,b)=\sum_g a(g)\overline{b(g)}$，零空间仅含零。由于 $\ell^1(G)\subseteq\ell^2(G)$ 且含有有限支撑的稠密子空间，商空间的 Hilbert 完成便是 $\ell^2(G)$，循环向量 $[\delta_e]$ 对应 $\delta_e$。$\pi_\varphi(a)$ 在稠密的 $\ell^1(G)$ 上按卷积左乘，第一章的左正则表示也给出同一卷积式。两者是有界算子，所以在 $\ell^2(G)$ 上处处相同。

</div>

<div data-mb-solution="sol-involutive-banach-02-04" data-mb-for="involutive-banach-02-04">

**2.4** 对任意 $\lambda>\|a\|$，由引理 2.3 取 $b$ 使 $b^*b=\lambda^2 1-a^*a$。这已经是 $A$ 内的代数等式。用含幺对合同态作用，得

$$
\lambda^2 I-\Psi(a)^*\Psi(a)=\Psi(b)^*\Psi(b).
$$

对任意 $\xi\in H$ 在两边读内积，有 $\lambda^2\|\xi\|^2-\|\Psi(a)\xi\|^2=\|\Psi(b)\xi\|^2\geq0$。故 $\|\Psi(a)\|\leq\lambda$。令 $\lambda\downarrow\|a\|$，得到所求界。此证明只把 $\Psi$ 用于已经构造完成的代数元素，并未要求它保存任何无穷级数的极限。

</div>

<div data-mb-solution="sol-involutive-banach-02-05" data-mb-for="involutive-banach-02-05">

**2.5** 由对合相容性，

$$
\langle\rho(a)\eta,\rho(b)\eta\rangle
=\langle\rho(b^*a)\eta,\eta\rangle
=\varphi(b^*a)
=\langle[a],[b]\rangle.
$$

因此零空间中的元素映到零，$V[a]=\rho(a)\eta$ 良定义且为线性等距。由 $\eta$ 的循环性，$V$ 的像稠密。于是它延伸成到 $H$ 的满射等距，保持内积，故为酉同构。单位给 $V\xi_\varphi=\rho(1)\eta=\eta$。对稠密类 $[a]$，有 $V\pi_\varphi(c)[a]=\rho(ca)\eta=\rho(c)V[a]$。由连续性得 $V\pi_\varphi(c)=\rho(c)V$ 对每个 $c$ 成立。

</div>
