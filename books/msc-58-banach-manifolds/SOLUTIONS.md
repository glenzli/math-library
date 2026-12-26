# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**解答 1.1。** 令 $a=(2^{-j})_{j\ge 1}$。由几何级数，$\|a\|_2^2=\sum_{j\ge1}4^{-j}=1/3$。对任意 $x\in\ell^2$，Cauchy–Schwarz 不等式给出 $\sum_{j\ge1}|2^{-j}x_j|\le\|a\|_2\|x\|_2$，故级数绝对收敛，$L(x)=\langle a,x\rangle$ 是有界线性泛函。取 $x=a/\|a\|_2$ 达到上界，得 $\|L\|=1/\sqrt 3$。

由线性性，

$$
\Phi(x+h)-\Phi(x)=2L(x)L(h)+L(h)^2.
$$

余项满足 $|L(h)^2|\le\|L\|^2\|h\|_2^2$，故 $D\Phi(x)h=2L(x)L(h)$。对 $x,y\in\ell^2$，两导数的差的范数不超过 $2\|L\|^2\|x-y\|_2$，故 $\Phi$ 是 $C^1$ 的。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**解答 1.2。** 固定 $f\in U$，令 $m=\min f>0$。若 $\|h\|_\infty<m/2$，则 $f+h$ 处处大于 $m/2$，这验证了 $U$ 为开集。此时倒数连续，且逐点恒等式

$$
\frac{1}{f+h}-\frac{1}{f}=-\frac{h}{f^2}+\frac{h^2}{f^2(f+h)}
$$

给出有界线性主项 $DR(f)h=-h/f^2$。右侧余项的上确界范数至多 $2m^{-3}\|h\|_\infty^2$，所以它是 Fréchet 意义下的余项。

若 $g$ 满足 $\|g-f\|_\infty<m/2$，则 $\|1/f-1/g\|_\infty\le 2m^{-2}\|f-g\|_\infty$ 且 $\|1/f+1/g\|_\infty\le 3/m$。因此

$$
\|DR(f)-DR(g)\|
\le\|f^{-2}-g^{-2}\|_\infty
\le 6m^{-3}\|f-g\|_\infty.
$$

导数在每个 $f\in U$ 都连续，故 $R$ 为 $C^1$。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**解答 1.3。** 在 $x\ne 0$ 的开集上，$N$ 是平方和 $q$ 与正半轴上的平方根的复合，所以为 $C^1$。链式法则给出

$$
DN(x)h=\frac{\langle x,h\rangle}{\|x\|_2}.
$$

Cauchy–Schwarz 不等式给出范数上界 $1$，而 $h=x/\|x\|_2$ 使它取到 $1$，故 $\|DN(x)\|=1$。在原点，沿任一非零向量 $h$ 的差商等于 $(|t|/t)\|h\|_2$，当 $t$ 从两侧趋于零时极限不同。Fréchet 可微会给出该方向的双侧极限，故原点没有 Fréchet 导数。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**解答 1.4。** 正第一坐标图中，球面上的第二坐标等于 $z_1$。因此所问变换的定义域为 $\{z\in H:\|z\|_2<1,\ z_1>0\}$，公式为

$$
\tau(z)=\left(\sqrt{1-\|z\|_2^2},z_2,z_3,\ldots\right).
$$

在 $z^0=\phi_{1,+1}(p)=(3/5,0,\ldots)$ 处，第一项的微分是 $-\langle z^0,h\rangle/\sqrt{1-\|z^0\|_2^2}=-3h_1/4$，其余项照读。因此

$$
D\tau(z^0)h=(-3h_1/4,h_2,h_3,\ldots).
$$

值点为 $\tau(z^0)=(4/5,0,\ldots)$。因为正第一坐标与正第二坐标的两图互相转换，逆变换的微分是上式的算子逆，即 $w\mapsto(-4w_1/3,w_2,w_3,\ldots)$。也可直接将 $\tau$ 的公式用于交换两张图之后的坐标，此时分母为 $3/5$，得到同一结果。

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**解答 1.5。** 由反三角不等式，$\|p+tw\|_2\ge1-|t|\|w\|_2$，故在含零的足够小区间内可归一化。若 $w=0$，公式直接给出常曲线。一般情形下，由 $C^1$ 长度函数在非零向量处的公式，以及实倒数的可微性，$\gamma_w$ 作为 $H$ 值映射为 $C^1$。取含 $p$ 的球面图并缩小参数区间，球面坐标只是对该 $H$ 值映射作有界线性投影，所以它也是 $C^1$ 球面曲线。

沿参数 $t$，长度满足 $\|p+tw\|_2=1+t\langle p,w\rangle+o(|t|)$。因此

$$
\frac{\gamma_w(t)-p}{t}
=\frac{w-\frac{\|p+tw\|_2-1}{t}p}{\|p+tw\|_2}
\longrightarrow w-\langle p,w\rangle p.
$$

这就是 $di_p[\gamma_w]$，其内积与 $p$ 为零。由包含映射在切空间上的单射性，两条曲线等价当且仅当 $w_1-w_2=\langle p,w_1-w_2\rangle p$，即 $w_1-w_2\in\mathbb R p$。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**解答 2.1。** 令 $t=\lambda(x)$。因为 $\lambda(v)=1$，有 $\lambda(f(x))=t+t^2$。函数 $p(t)=t+t^2$ 在 $(-1/4,1/4)$ 上微分为 $1+2t>0$，它把该区间双射到 $(-3/16,5/16)$。其逆为 $r(s)=(\sqrt{1+4s}-1)/2$。

因此像包含在条带 $W=\{y:-3/16<\lambda(y)<5/16\}$ 中。对 $y\in W$，令 $t=r(\lambda(y))$，$x=y-t^2v$。则 $\lambda(x)=\lambda(y)-t^2=t$，故 $x$ 属于原条带且 $f(x)=y$。任何一个满足条件的原像都必须有读数 $t$，所以此解唯一。$f^{-1}(y)=y-r(\lambda(y))^2v$ 在开条带 $W$ 上为 $C^1$，因为 $1+4\lambda(y)>0$。由 $r'(\lambda(y))=(1+2t)^{-1}$ 得

$$
D(f^{-1})(y)h=h-\frac{2t}{1+2t}\lambda(h)v.
$$

$f$ 本身为 $C^1$，因为 $x\mapsto\lambda(x)$ 有界线性，平方和乘常向量均给出 $C^1$ 复合。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**解答 2.2。** 左移 $S$ 有界，范数不超过一。平方项的余项为 $h_1^2e_1$，范数至多 $\|h\|_2^2$，故 $DG(x)h=Sh+2x_1h_1e_1$，导数随 $x$ 连续。于是 $L=DG(0)=S$，可取 $R(z)=(0,z_1,z_2,\ldots)$，它有界且 $SR=I$。此时 $P=I-RS$，$Px=x_1e_1$，且 $K=\ker S=\mathbb R e_1$。

定理 2.8 定义的坐标为

$$
\Theta(x)=(x_1e_1,Sx+x_1^2e_1),\qquad
\Theta^{-1}(te_1,z)=te_1+R(z-t^2e_1).
$$

直接代入可见这个公式在整个乘积空间都给出逆，两方向都是 $C^1$ 的。令 $z=0$，得 $G^{-1}(0)=\{te_1-t^2e_2:t\in\mathbb R\}$。在零点，坐标参数 $t$ 的导数为 $e_1$，故切空间经包含识别为 $\mathbb R e_1=\ker S$。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**解答 2.3。** 对 $\|h\|_\infty\le1$，逐点 Taylor 估计给出

$$
|e^{f(t)+h(t)}-e^{f(t)}-e^{f(t)}h(t)|
\le \tfrac12 e^{\|f\|_\infty+1}\|h\|_\infty^2.
$$

积分后仍有这个上界，所以 $DJ(f)h=\int_0^1 e^{f(t)}h(t)\,dt$ 是有界线性导数。$\|DJ(f)-DJ(g)\|\le\|e^f-e^g\|_\infty$，右端在 $g\to f$ 时趋于零，由实指数函数在有界区间的一致 Lipschitz 估计可知 $J$ 是 $C^1$ 的。

令 $s=\int_0^1 f(t)\,dt$，$k=f-s\mathbf 1$，则 $\int_0^1 k=0$，且分解唯一。记 $K=\{k\in X:\int_0^1 k=0\}$。对任意 $k\in K$，

$$
J(k+s\mathbf 1)=e^s\int_0^1 e^{k(t)}\,dt.
$$

积分为正，故唯一解为 $s(k)=-\log \int_0^1 e^{k(t)}\,dt$。该函数在 $K$ 上为 $C^1$，$s(0)=0$，且 $Ds(0)h=-\int_0^1 h=0$ 对 $h\in K$ 成立。在 $f=0$，有 $DJ(0)h=\int_0^1 h(t)\,dt$，右逆为 $c\mapsto c\mathbf 1$，故由定理 2.8，切空间正是 $K$。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**解答 2.4。** 从范数公式有 $\|T(x)\|_2^2=\sum_{n\ge1}|x_n|^2/n^2\le\|x\|_2^2$。各坐标的系数均非零，故 $T$ 单射。任意有限支撑序列 $y$ 可由同样有限支撑的 $x_n=ny_n$ 得到。取截断可见有限支撑序列稠密，故 $\operatorname{im}T$ 稠密。

取 $y_n=1/n$，它属于 $\ell^2$，因为当 $n\ge2$ 时 $1/n^2\le 1/(n(n-1))$，右端级数收敛。若 $y=Tx$，则 $x_n=1$ 对各 $n$ 成立，这与 $x\in\ell^2$ 矛盾。任意非零倍数 $\alpha y$ 同样不在像中，而可通过令 $|\alpha|$ 小使之进入目标的任意零点开球。

若 $V$ 是零点的任一开邻域，取 $\rho>0$ 使 $B_H(0,2\rho)\subset V$。各 $x^{(n)}=\rho e_n$ 均在 $V$，而 $Tx^{(n)}=(\rho/n)e_n$ 在 $T(V)$ 的相对拓扑中趋于零。唯一的原像 $x^{(n)}$ 不趋于零，故 $T|_V$ 到其像的逆在零点不连续。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**解答 2.5。** 因为 $MR=I_Z+(M-L)R$，由引理 2.2，$MR:Z\to Z$ 可逆，且 $\|(MR)^{-1}\|\le (1-\delta)^{-1}$。因此

$$
R_M=R(MR)^{-1},\qquad MR_M=I_Z,\qquad
\|R_M\|\le\frac{\|R\|}{1-\delta}.
$$

按命题 2.6，任意 $x\in E$ 可唯一写成 $x=k+Rz$，其中 $k\in\ker L$，$z=Lx\in Z$。有 $Mx=0$ 当且仅当 $Mk+MRz=0$，也就是 $z=-(MR)^{-1}Mk$。故

$$
\ker M=\{k-R_M Mk:k\in\ker L\},
$$

这正是有界线性算子 $k\mapsto -R_M Mk\in R(Z)$ 的图。投影 $I_E-RL$ 把该图的向量 $k-R_M Mk$ 送回 $k$，所以图参数与核中的向量一一对应。

</div>
