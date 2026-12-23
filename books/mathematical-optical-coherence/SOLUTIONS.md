# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 两臂的平均振幅分别为 $(1-1)/2=0$ 和 $(i-i)/2=0$。每臂在两个样本上的模都是 $1$，所以 $I_1=I_2=1$。两个样本的交叉乘积分别为 $1\cdot i=i$ 和 $(-1)(-i)=i$，故 $\Gamma=i$。

由命题 1.2，$I(\phi)=2+2\operatorname{Re}(ie^{i\phi})=2-2\sin\phi$。最大值为 $4$，恰在 $\phi=-\pi/2+2k\pi$ 时取得；最小值为 $0$，恰在 $\phi=\pi/2+2k\pi$ 时取得，其中 $k\in\mathbb Z$。按定义 1.7，$V=(4-0)/(4+0)=1$。

若先取平均振幅，得到 $|\mathbb E A_1+e^{i\phi}\mathbb E A_2|^2=0$，与 $\phi$ 无关。例如在 $\phi=0$ 时，两个合振幅为 $1+i$ 和 $-(1+i)$，它们的平均为零，但模平方都是 $2$，平均强度为 $2$。平均振幅相消不等于平均强度为零。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 两臂强度均为 $1$，由命题 1.2 和 1.8，$\Gamma=p+(1-p)e^{i\alpha}$，且 $V=|\Gamma|$。因此
$$
\begin{aligned}
V^2
&=p^2+(1-p)^2+2p(1-p)\cos\alpha\\
&=1-4p(1-p)\sin^2(\alpha/2).
\end{aligned}
$$
若 $\alpha=0$，则 $V=1$，每个 $p$ 都使它达到最小值。若 $0<\alpha\le\pi$，则 $\sin^2(\alpha/2)>0$，所以要使 $V^2$ 最小，须使 $p(1-p)$ 最大。由 $p(1-p)=1/4-(p-1/2)^2$，唯一的最优权重是 $p=1/2$。此时 $V^2=\cos^2(\alpha/2)$，故最小可见度为 $\cos(\alpha/2)$。

由命题 1.6 和 1.8，平均曲线没有起伏等价于 $V=0$，所以恰在 $\alpha=\pi$ 且 $p=1/2$ 时发生。又因 $S=2>0$，最暗处为零等价于 $V=1$。上式表明这恰在 $\alpha=0$ 或 $p\in\{0,1\}$ 时发生。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 写 $\Gamma=x+iy$，其中 $x,y$ 为实数。由命题 1.2，
$$
I(\phi)=S+2x\cos\phi-2y\sin\phi.
$$
代入 $0,\pi$ 得 $S+2x=14$、$S-2x=6$，所以 $S=10$、$x=2$。代入 $\pi/2$ 得 $10-2y=4$，所以 $y=3$。因此 $\Gamma=2+3i$，且 $I(3\pi/2)=10+2\cdot 3=16$。由命题 1.8，
$$
V=\frac{2|\Gamma|}{S}=\frac{\sqrt{13}}5.
$$
所给单臂强度虽然满足 $9+1=S$，却不满足命题 1.4 的上界：$|\Gamma|^2=13$，而 $I_1I_2=9$。所以这两个单臂强度不能与前三个读数同时成立。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 若模型存在，命题 1.4 直接给出 $|g|^2\le ab$，即 $|g|\le\sqrt{ab}$。

反过来，设 $|g|\le\sqrt{ab}$。若 $ab=0$，则 $g=0$，取一个权重为 $1$ 的样本，令 $A_1=\sqrt a$、$A_2=\sqrt b$ 即可。它们的模平方分别为 $a,b$，交叉乘积为零。

若 $ab>0$，取单位复数 $u$，使 $g=|g|u$；当 $g=0$ 时可取 $u=1$。设
$$
p=\frac12\left(1+\frac{|g|}{\sqrt{ab}}\right).
$$
给两个样本权重 $p$ 和 $1-p$。在两个样本上都令 $A_1=\sqrt a$，并让 $A_2$ 分别取 $\sqrt b\,u$ 和 $-\sqrt b\,u$。由假设，$p\in[1/2,1]$，所以权重合法；若一个权重为零，可以省去对应样本。每臂的模长固定，故平均强度分别为 $a,b$。按命题 1.2 中 $\Gamma$ 的定义，交叉乘积的平均为
$$
\sqrt{ab}\,u\bigl(p-(1-p)\bigr)=|g|u=g.
$$
构造满足全部要求。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记 $C=\overline{A_1}A_2$。由命题 1.2 的证明，$C$ 可积；$M$ 也有限，因为 $(|A_1|-|A_2|)^2\le |A_1|^2+|A_2|^2$。展开两个模平方并相减，由 $|C|=|A_1||A_2|$ 得
$$
I(\phi)-M=2\mathbb E\bigl[|C|+\operatorname{Re}(e^{i\phi}C)\bigr]\ge0.
$$
这里被平均的量逐样本非负，因为任意复数 $z$ 都满足 $\operatorname{Re}z\ge-|z|$。所以 $I_{\min}\ge M$。

若 $I_{\min}=M$，由命题 1.6 取一个达到最小值的 $\phi_*$。对上式中被平均的非负量用引理 1.3，得到 $\operatorname{Re}(e^{i\phi_*}C)=-|C|$ 几乎处处。复数的实部等于其模的负值，当且仅当这个复数是非正实数。因此 $e^{i\phi_*}C=-|C|$ 几乎处处，取 $u=-e^{-i\phi_*}$ 即得所需条件。反过来，若存在这样的单位复数 $u$，选固定相位 $\phi$ 使 $e^{i\phi}u=-1$，则 $e^{i\phi}C=-|C|$ 几乎处处，上式给出 $I(\phi)=M$，故 $I_{\min}=M$。在 $C=0$ 的样本上，这个条件不限制相位。

严格不等式的例子：取两个等权样本，$(A_1,A_2)$ 分别为 $(1,1)$ 和 $(1,i)$。有 $I_1=I_2=1$、$M=0$、$\Gamma=(1+i)/2$。由命题 1.6，$I_{\min}=2-\sqrt2>0$。

达到等号但不完全相干的例子：取两个等权样本，$(A_1,A_2)$ 分别为 $(1,3)$ 和 $(3,1)$。有 $I_1=I_2=5$、$\Gamma=3$、$M=4$。由命题 1.6，$I_{\min}=10-6=4=M$；但按定义 1.5，$|\gamma|=3/5<1$。两个样本的相对相位相同，因而同一个相位可以使两路在每个样本中都反向；两臂的模长之比却不相同，因而并非完全相干。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。**　由命题 2.2 证明中的强度公式，
$$
J(\phi,\tau_*)=4(1+1/4)+2(1)(1/2)\Re(2i e^{i\phi})
             =5-2\sin\phi.
$$
因此最亮时 $\phi=3\pi/2$、强度为 $7$；最暗时 $\phi=\pi/2$、强度为 $3$。相位均按模 $2\pi$ 计。可见度为 $(7-3)/(7+3)=2/5$。

固定 $\tau_*$ 时，$|g(\tau_*)|=|2i|/4=1/2$。因此只调 $b$ 得
$$
V(\tau_*)=\frac{2b}{1+b^2}\cdot\frac12=\frac{b}{1+b^2}.
$$
由 $1+b^2-2b=(b-1)^2\ge0$，此值不超过 $1/2$，且恰在 $b=1$ 时达到。配平两路可以消除强度不等造成的损失，但不能把这一时差处的 $|g|$ 提到 $1$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。**　两路等强使两套装置的 $V_0$ 都为 $1$。由命题 2.4，宽度为 $B$ 和 $3B/2$ 时，第一个正时差零点依次是
$$
\frac{2\pi}{B},\qquad \frac{2\pi}{3B/2}=\frac{4\pi}{3B}.
$$
首零确实向零时差靠近了。但在共同的时差 $\tau_*=2\pi/B$ 处，两者的可见度依次为
$$
|\operatorname{sinc}(\pi)|=0,\qquad
|\operatorname{sinc}(3\pi/2)|=\frac{2}{3\pi}>0.
$$
此时较宽的谱反而给出更高的可见度。谱宽增大压缩的是整个包络的时差尺度，不是把包络在每个固定时差处都压低。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。**　两路都有光，所以 $V(0)>0$。由命题 2.5，
$$
V(\tau)\ge V(0)/2
\quad\Longleftrightarrow\quad
e^{-\sigma^2\tau^2/2}\ge\frac12
\quad\Longleftrightarrow\quad
|\tau|\le\frac{\sqrt{2\ln 2}}{\sigma}.
$$
故 $T=2\sqrt{2\ln 2}/\sigma$。定义 2.6 给出 $W=2\sqrt{2\ln 2}\,\sigma$，所以 $WT=8\ln 2$。这里的时间宽度取的是可见度的半高全宽，不是可见度平方的半高全宽。

在给定的 $\tau_*$ 处，$e^{-\sigma^2\tau_*^2/2}=1/2$。时差加倍，指数变为原来的四倍，故
$$
V(2\tau_*)=\frac45\left(\frac12\right)^4=\frac1{20}.
$$

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。**　两带互不重叠，每带的归一化密度为 $1/(2w)$。在命题 2.3 的积分中，上带令 $\Omega=d+u$，下带令 $\Omega=-d+u$。两带剩下同一个区间 $-w/2\le u\le w/2$，所以
$$
F(\tau)=\frac{e^{id\tau}+e^{-id\tau}}2
         \cdot\frac1w\int_{-w/2}^{w/2}e^{iu\tau}\,du
       =\cos(d\tau)\operatorname{sinc}(w\tau/2).
$$
最后一个积分是命题 2.4 中宽度为 $w$ 的矩形谱积分。由命题 2.2，归一化包络为 $|\cos(d\tau)\operatorname{sinc}(w\tau/2)|$。

余弦因子的第一个正零点为 $\pi/(2d)$，矩形因子的第一个正零点为 $2\pi/w$。由 $d>w/2$，前者小于 $\pi/w$，所以乘积的第一个正零点是 $\pi/(2d)$。

固定 $w>0$ 时，包络不超过 $2/(w|\tau|)$（$\tau\ne0$），因此在 $|\tau|\to\infty$ 时趋于零。固定 $\tau$ 时，$\operatorname{sinc}(w\tau/2)\to1$，故 $w\to0$ 的极限是 $|\cos(d\tau)|$，正是两条谱线的包络。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。**　因为 $p$ 为偶函数，命题 2.3 中正弦部分的积分为零，故
$$
F(\tau)=\int_{\mathbb R}p(\Omega)\cos(\Omega\tau)\,d\Omega.
$$
由 $1-\cos x\le x^2/2$，有 $F(\tau)\ge 1-m_2\tau^2/2$，所以在零时差附近 $F(\tau)>0$。两路都有光，由命题 2.2，在这邻域中 $V(\tau)/V(0)=|F(\tau)|=F(\tau)$。

对每个固定的 $\Omega$，$(1-\cos(\Omega\tau))/\tau^2\to\Omega^2/2$。这个商非负且不超过 $\Omega^2/2$；乘上 $p(\Omega)$ 后，上界可积。因此由支配收敛，
$$
\lim_{\tau\to0}\frac{1-F(\tau)}{\tau^2}
=\lim_{\tau\to0}\int_{\mathbb R}
  \frac{1-\cos(\Omega\tau)}{\tau^2}p(\Omega)\,d\Omega
=\frac{m_2}{2}.
$$

矩形谱的二阶矩是 $B^{-1}\int_{-B/2}^{B/2}\Omega^2\,d\Omega=B^2/12$；命题 2.5 的证明给出高斯谱的二阶矩 $\sigma^2$。两者有相同的二次下降系数，当且仅当 $B=\sqrt{12}\,\sigma$。这只保证零时差附近的二次项相同。矩形谱仍在 $2\pi/B$ 处有首个正零点，而高斯谱没有有限时差零点。

</div>


## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 令 $q=kb/z$。观察点对称，所以 $x_2^2-x_1^2=0$。在积分中换变量 $u=s-s_0$，可得

$$
\gamma_{\mathrm{par}}
=\frac1W\int_{s_0-W/2}^{s_0+W/2}e^{iqs}\,ds
=e^{iqs_0}\operatorname{sinc}(qW/2).
$$

这个式子在 $q=0$ 也成立，因为积分为 $1$。光路配平后，可见度为 $\left|\operatorname{sinc}(\pi b W/(\lambda z))\right|$，第一个正零点是 $b=\lambda z/W$。$s_0$ 只出现在单位模的因子 $e^{iqs_0}$ 中，无法由首零读出，事实上无法从这些可见度读数读出。要识别位移，至少要增加对复相位的测量并给出相位参考。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 按源权重求和，

$$
\widehat\mu(q)=\tfrac34 e^{-iqa/2}+\tfrac14 e^{iqa/2}.
$$

两项的相位之差为 $qa$，所以

$$
|\widehat\mu(q)|^2
=\tfrac{9}{16}+\tfrac1{16}+\tfrac38\cos(qa)
=1-\tfrac34\sin^2(qa/2).
$$

最小等强可见度是 $\sqrt{1/4}=1/2$，不存在到零的基线。第一次取到最小值时 $qa/2=\pi/2$，于是 $q=\pi/a$，$b=\lambda z/(2a)$。当 $b=n\lambda z/a$（$n\in\mathbb Z$）时，两个相位因子同向，可见度回到 $1$。这一结果是旁轴模型的周期性，不是任何有宽度的连续分布都能无限期复归。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 镜像分布为 $\mu^-=\tfrac14\delta_0+\tfrac34\delta_{-a}$，故

$$
\widehat\mu(q)=\tfrac14+\tfrac34 e^{iqa},\qquad
\widehat{\mu^-}(q)=\tfrac14+\tfrac34 e^{-iqa}.
$$

它们互为共轭，因而等强可见度关于任意基线都相同。对称观察点时前置的二次位置相位因子为一。在指定 $q$ 上两个复相干度分别为 $1/4+3i/4$ 和 $1/4-3i/4$，模同为 $\sqrt{10}/4$。若要用平移把支撑 $\{0,a\}$ 变成 $\{-a,0\}$，唯一可能的平移为 $-a$；它会将 $1/4$ 的权重移到 $-a$，与镜像在该处的 $3/4$ 不符。因此这不只是平移造成的模长歧义。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 基线 $b=0.80\,\text{mm}=8.0\times10^{-4}\,\text{m}$，源宽 $W=10^{-3}\,\text{m}$。二次位置相位为一，且

$$
\frac{\pi W b}{\lambda z}=1.6\pi,\qquad
V_{\mathrm{par}}=|\operatorname{sinc}(1.6\pi)|\simeq 0.1892.
$$

可以取 $M=0.90\,\text{mm}=9.0\times10^{-4}\,\text{m}$。用 $k=2\pi/(5.0\times10^{-7}\,\text{m})$，式 (3.3) 给出

$$
2(M/z)^2+\frac{kM^4}{4z^3}
=1.62\times10^{-6}+2.0611989\ldots\times10^{-6}
<3.7\times10^{-6}.
$$

未作旁轴近似的模型中，将强度积分里的源坐标 $s$ 换成 $-s$ 可把 $I(-x)$ 化为 $I(x)$，因为 $\mu$ 关于零点对称且距离只通过 $(x-s)^2$ 起作用。因此观察点等强，不需要另外调增益。由反三角不等式，复相干度的误差界也就是此处可见度的误差界。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 设 $S'$ 独立且与 $S$ 同分布。由独立性，

$$
|\widehat\mu(q)|^2=\mathbb E e^{iq(S-S')}=\mathbb E\cos(q(S-S')).
$$

最后一个等号是因为 $S-S'$ 和 $S'-S$ 同分布，正弦项平均为零。对 $q\ne0$，$0\le[1-\cos(q(S-S'))]/q^2\le (S-S')^2/2$，且当 $q\to0$ 时点态趋于 $(S-S')^2/2$。有限二阶矩允许用支配收敛。独立性给出 $\mathbb E(S-S')^2=2\operatorname{Var}(S)$，故

$$
\lim_{q\to0}\frac{1-|\widehat\mu(q)|^2}{q^2}=\operatorname{Var}(S).
$$

由支配收敛，$\widehat\mu(q)\to1$；再将上式的分子除以 $1+|\widehat\mu(q)|$，即得所求极限。若方差为零，$S$ 等于其均值几乎处处，$\widehat\mu(q)$ 是单位模的纯相位，等强可见度恒为 $1$。整个计算不需把光源中心放在零点。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 单路强度之和是 $7$。式 (4.3) 给出 $K_{12}=(9-7)/2+i(7-3)/2=1+2i$，所以

$$
K=\begin{pmatrix}2&1+2i\\1-2i&5\end{pmatrix},\qquad
J_{12}(\phi)=7+2\cos\phi-4\sin\phi.
$$

因此 $J_{12}(\pi)=5$、$J_{12}(3\pi/2)=11$，而可见度为 $2|1+2i|/7=2\sqrt5/7$。矩阵的第一个主元是 $2>0$，行列式为 $10-|1+2i|^2=5>0$；等价地，关于第一个坐标配方后，第二个平方项的系数为 $5-|1+2i|^2/2=5/2>0$。于是 $K$ 正定，命题 4.2 保证数据可实现，且秩为二，最少需要两个形状。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 记左上块为 $C=\left(\begin{smallmatrix}1&r\\r&1\end{smallmatrix}\right)$，右上列为 $d=(r e^{i\phi},r)^{\mathsf T}$。因 $0<r<1$，$C$ 正定且可逆。对任意 $x\in\mathbb C^2,t\in\mathbb C$，把二次型写成

$$
(x+C^{-1}dt)^* C (x+C^{-1}dt)
+\bigl(1-d^*C^{-1}d\bigr)|t|^2.
$$

因此 $K_\phi\succeq0$ 恰当 $1-d^*C^{-1}d\ge0$。必要性可取 $x=-C^{-1}dt$、$t\ne0$ 检查。由于

$$
C^{-1}=\frac1{1-r^2}\begin{pmatrix}1&-r\\-r&1\end{pmatrix},\qquad
d^*C^{-1}d=\frac{2r^2-2r^3\cos\phi}{1-r^2},
$$

条件化为 $1-3r^2+2r^3\cos\phi\ge0$。代入 $r=3/4$，得 $\cos\phi\ge22/27$。当余弦等于 $22/27$，配方后的第二项消失，第一项仍有两个正方向；变换 $(x,t)\mapsto(x+C^{-1}dt,t)$ 可逆，故秩恰为二。严格大于时三个方向均为正，秩为三；小于时存在负方向，不能成为相干矩阵。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 式 (4.1) 给出

$$
K=3\begin{pmatrix}1&i&-2\\-i&1&2i\\-2&-2i&4\end{pmatrix}
=3v v^*,\qquad v=(1,-i,-2)^{\mathsf T}.
$$

$v^*v=6$，故唯一非零特征值是 $18$，且 $v/\sqrt6$ 是单位特征向量。两列增益分别为 $(1,i,0)^{\mathsf T}/\sqrt2$ 与 $v/\sqrt6$，它们的范数都是一，内积为 $(1+(-i)(-i))/\sqrt{12}=0$。代入瞬时场，$Y_1=0$，而 $Y_2=(1-i\cdot i+4)X/\sqrt6=\sqrt6 X$。故 $K_Y=\operatorname{diag}(0,18)$。两个输出只保留了一个非零模态，却没有损失平均总强度。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 前两个坐标的对称向量 $(1,1,0)^{\mathsf T}/\sqrt2$ 的特征值为 $7$；反对称向量 $(1,-1,0)^{\mathsf T}/\sqrt2$ 的特征值为 $3$；第三坐标向量的特征值为 $4$。按强度排序，保留 $7,4$ 两项，由定理 4.4 得最优截断

$$
K_2=\begin{pmatrix}7/2&7/2&0\\7/2&7/2&0\\0&0&4\end{pmatrix}.
$$

Frobenius 误差为 $\sqrt{3^2}=3$，保留的总平均强度为 $\operatorname{tr}K_2=11$，原来是 $14$。题设的 $c$ 正是被删掉的反对称方向，故 $c^*Kc=3$ 而 $c^*K_2c=0$。矩阵总体意义下的最优，不意味着任意指定输出的强度都不变。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 两种随机量均值为零，且 $\mathbb E|Z|^2=1$、$\mathbb E|W|^2=\tfrac12\cdot0+\tfrac12\cdot2=1$。按共轭在第一路的约定，两组相干矩阵均为

$$
K=\begin{pmatrix}1&i\\-i&1\end{pmatrix}.
$$

第一组的瞬时强度 $|Z|^2$ 恒为一，故均值为一、方差为零。第二组的 $|W|^2$ 等概率为零或二，故均值也是一，但方差为 $(0-1)^2/2+(2-1)^2/2=1$。每种增益组合的平均强度是同一个 $c^*Kc$；强度方差需要振幅的四阶信息。两组的两路都完全相干，这也不要求瞬时强度在不同样本中固定。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 把第一点的相位取为零。同相照明时，场在此像点为 $2+(1+i)=3+i$，强度为 $10$。在第二点额外加入相位 $\pi/2$，第二项乘 $i$，于是总场 $2+i(1+i)=1+i$，强度为 $2$。若两点二阶不相关，按式 (5.1) 不留交叉项，平均强度是 $|2|^2+|1+i|^2=6$。改变第二点的相位对这个最后的结果没有影响，因为零交叉相关乘任何相位仍为零。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 式 (5.3) 的积分中，指数改为 $e^{2\pi i\xi(x-x_0)}$，所以 $h_0(x)=h(x-x_0)$。孔径模平方不变，故单位积分点扩散函数为 $p_0(x)=p(x-x_0)$，取 Fourier 变换得 $T_0(\nu)=e^{-2\pi i x_0\nu}T(\nu)$。其模仍为 $|T|$。对于式 (5.5) 中留下的条纹，相位多了 $-2\pi x_0\nu$，也就是整条输出平移 $x_0$，并没有改变条纹对比度。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 记 $L_W(v)=(W-|v|)_+$。同一孔径条的两次出现产生一次 $L_W(\nu)$，两条合计 $2L_W(\nu)$。两条不同中心相差 $2a$，按两个顺序相关时分别得到 $L_W(\nu-2a)$ 与 $L_W(\nu+2a)$。因为原孔径两条不交，$C(0)=2W$，故
$$
T(\nu)=\frac{2L_W(\nu)+L_W(\nu-2a)+L_W(\nu+2a)}{2W}.
$$
正频率在 $(W,\,2a-W)$ 没有任何重叠，传递为零。再向上，外侧瓣在 $\nu=2a$ 达局部峰值 $1/2$，此处孔径由跨条配对而非同条重叠提供传递。$a>W$ 保证空档非空且这些峰不重叠。这个例子说明，支撑范围给一个总截止上界，并不保证截止前每个频率都能通过。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** $P(\xi+\nu)\overline{P(\xi)}$ 只有 $\xi,\xi+\nu\in[-B,B]$ 时非零，此时相位为 $\pi\alpha[(\xi+\nu)^2-\xi^2]=2\pi\alpha\nu(\xi+\nu/2)$。令 $u=\xi+\nu/2$，则重叠区以 $u=0$ 为中心，长度 $L=2B-|\nu|>0$，所以
$$
T(\nu)=\frac1{2B}\int_{-L/2}^{L/2}e^{2\pi i\alpha\nu u}\,du
=\frac{L}{2B}\operatorname{sinc}(\alpha\nu L).
$$
分母是 $\int |P|^2=2B$。令 $\alpha=0$ 时回到三角传递；$\nu=0$ 时 $L=2B$、$\operatorname{sinc}(0)=1$，故仍然归一为 $1$。当 $|\nu|\ge2B$，重叠区没有正长度，传递为零。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 因通道间二阶不相关，合成的是两条强度而非两条振幅；归一化后点扩散函数为 $[p(x-d)+p(x+d)]/2$。由平移公式，传递函数为
$$
T_{\mathrm{mix}}(\nu)
=\tfrac12\bigl(e^{-2\pi i d\nu}+e^{2\pi i d\nu}\bigr)T(\nu)
=\cos(2\pi d\nu)T(\nu).
$$
例如取矩形孔径的点扩散函数，对应半宽 $B>0$，并令 $d=1/(4B)$。在 $\nu=B$ 处，两个单通道的模都为 $1/2$，但相位乘子为 $-i$ 与 $i$，合成传递为零。不相干叠加强度虽然没有光场的相消干涉，但两张强度图的明暗条纹若错开半周期，平均后仍可没有调制。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 由 $\mathbb E\overline Z_1 Z_2=0$ 和 $\mathbb E|Z_j|^2=1$，两路平均强度是 $A,B$，交叉相关为 $\sqrt{AB}\,c$。两路由独立正则复高斯量线性组合而来，故 $J$ 恒为零。于是 $\gamma_{12}=c$，由定理 6.1 两强度的协方差为 $AB|c|^2$，$g^{(2)}_{12}=1+|c|^2$。将 $c$ 改成 $ic$，复相干度乘 $i$（若 $c=0$ 同样为零），强度协方差与归一化强度相关都不变。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** $K_{12}=\mathbb E(\overline Z^2)=0$，两个 $J$ 的对角元也分别是 $\mathbb E Z^2$ 与 $\mathbb E\overline Z^2$，均为零；然而 $J_{12}=\mathbb E|Z|^2=1$。故式 (6.1) 给强度协方差 $1$，两强度均值都为 $1$，所以 $g^{(2)}_{12}=2$。直接看，两个瞬时强度都等于 $|Z|^2$，四阶矩 $\mathbb E|Z|^4=2$ 又给同一结果。若误把各路 $J_{jj}=0$ 当成整个向量正则，就会把非零的第二项丢掉。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 展开
$$
|E_j|^2=|a_j|^2+|U_j|^2+\overline{a_j}U_j+a_j\overline{U_j}.
$$
确定的项不进入协方差。二次项与一次项的交叉平均为零，因为中心化高斯向量与其相反数同分布，三次量取平均为零。二次项之间的协方差为 $|K^U_{jm}|^2$。一次项的乘积平均中，含 $\mathbb E(U_j U_m)$ 或其共轭的两项为零；另外两项互为共轭，其和为 $2\operatorname{Re}(a_j\overline{a_m}K^U_{jm})$。因此
$$
\operatorname{Cov}(|E_j|^2,|E_m|^2)
=|K^U_{jm}|^2+2\operatorname{Re}(a_j\overline{a_m}K^U_{jm}).
$$
所给例里 $K^U_{12}=1$、$a_1\overline{a_2}=-1$，协方差就是 $1-2=-1$。定理 6.1 的中心化条件是关于振幅，而不只是最后减掉了强度均值。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 每个 $|Z_j|^2$ 均值和方差均为 $1$，两者独立。故 $\mathbb E Q=\lambda_1+\lambda_2$、$\operatorname{Var}Q=\lambda_1^2+\lambda_2^2$，从而
$$
n_{\mathrm{eff}}=\frac{(\lambda_1+\lambda_2)^2}{\lambda_1^2+\lambda_2^2}.
$$
固定总权重 $L>0$，用 $\lambda_1^2+\lambda_2^2=[L^2+(\lambda_1-\lambda_2)^2]/2$，相对方差的最小值是 $1/2$，只在两权重相等时达到。若一项趋零、总权重保持 $L$，相对方差趋 $1$、有效模数也趋 $1$。分子仍是总信号平方，真正下降的是被两项独立性分摊的方差。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 由两个模态不相关，
$$
g_1(\tau)=\cos(\omega t)\cos(\omega(t+\tau))
+\sin(\omega t)\sin(\omega(t+\tau))=\cos(\omega\tau).
$$
方差由 (6.4) 的等价双积分给出。把 $\cos^2(\omega(t-s))$ 拆为常数 $1/2$ 和一半的复指数实部，积分中 $\int_0^T\int_0^T e^{2i\omega(t-s)}\,dt\,ds=|\int_0^T e^{2i\omega t}dt|^2$。因此
$$
\frac{\operatorname{Var}Q_T}{I^2}
=\frac12+\frac{1}{2T^2}\left|\int_0^T e^{2i\omega t}\,dt\right|^2
=\frac12+\frac12\left(\frac{\sin(\omega T)}{\omega T}\right)^2.
$$
$T\to\infty$ 后只剩 $1/2$，而不是零。等价地，曝光变长时 $\sin^2,\cos^2$ 的时间平均各趋 $1/2$、交叉项趋零，故每次曝光趋于 $I(|Z_1|^2+|Z_2|^2)/2$；这仍然包含由两份固定随机振幅带来的噪动。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 按式 (7.1)，每条从 $i$ 指向 $j$ 的边加上 $\theta_j-\theta_i$。因此三条更新后的归一化相位依次为
$$
\pi/6-5\pi/6=-2\pi/3,\qquad
-\pi/4+2\pi/3=5\pi/12,\qquad
\pi/3-\pi/6=\pi/2.
$$
其和为 $\pi/4$，与变换前 $\pi/6-\pi/4+\pi/3=\pi/4$ 一致。归一化各模长仍为 $1/4$。未归一化时，每个站的增益模长在两条边中出现，所以闭合乘积的模长乘 $2^2\cdot3^2\cdot1^2=36$，从 $1/64$ 变为 $9/16$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 固定 $u_1=1$，再依次令 $u_2=u_1\overline{\eta_{12}}$、$u_3=u_2\overline{\eta_{23}}$、$u_4=u_3\overline{\eta_{34}}$，便使变换后的前三条边为 $1$。最后一条变为
$$
\overline u_4 u_1\eta_{41}=\eta_{12}\eta_{23}\eta_{34}\eta_{41}.
$$
这正是原四边环的单位闭合乘积。图只有一个基本环（$m-n+c=4-4+1=1$），该环有四条边，不需要有弦或三角形。若连最后一边也未观测，图成为树，就没有这项不变量。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 以站 $1$ 为中心，取所有 $1j$ 作生成树。每条不在树上的边 $ij$（$i,j\ne1$）和这两站到 $1$ 的树路径组成一个三角形。因此需测的基本环数是 $\binom{n-1}{2}=(n-1)(n-2)/2$。记单位闭合乘积为 $U_{ijk}=\eta_{ij}\eta_{jk}\eta_{ki}$。对 $i,j,k\ne1$，
$$
U_{1ij}U_{1jk}U_{1ki}=U_{ijk},
$$
因为每条连接站 $1$ 的边都与反向边各出现一次，模为 $1$ 的两因子相消。因此额外的三角形相位是这些基本相位的和（模 $2\pi$）；若改用非单位的相干乘积，还需要计入相消边的模长平方。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 按正指数约定 $\widehat\mu(q)=(1+p e^{iqd})/(1+p)$。前两条基线都给 $(1+ip)/(1+p)$，最后一条给正实数 $(1-p)/(1+p)$。因此闭合乘积为
$$
\frac{(1-p)(1+ip)^2}{(1+p)^3},
$$
闭合相位是 $2\arctan p$（模 $2\pi$）。整体平移会给每条基线乘 $e^{iq_{ij}s_0}$，由于三条 $q$ 的和是零，总乘积不变。关于原点反射则将每个 Fourier 值换成共轭，使相位变成 $-2\arctan p$。没有把两个动作混为一谈：前者不改变闭合的方向信息，后者反转它。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 可取 $q_{12}d=q_{23}d=\pi$、$q_{31}d=-2\pi$，三条均非零且满足闭合关系。这对应三个沿一线等间隔的理想取光位置。两个 Fourier 值为 $(1-p)/(1+p)>0$，另一个为 $1$，故闭合积为正，相位为 $0$。两个不等亮点若关于某一点中心对称，反射只能交换这两个不同的位置（中心为其中点），但交换后二者权重不相等，所以不可能。对称性推出所述相位条件是单向命题，不能从一组三个基线值作逆推。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 独立中心化光的交叉相干为零，故 $B=0$，式 (8.1) 给 $g^{(3)}=1$。从强度直接计算，独立性使三个强度的乘积平均等于各自平均的乘积，同样得到 $1$。

完全相干时 $\gamma_{ij}=\overline a_i a_j/(|a_i||a_j|)$，所以三条模长均为 $1$，闭合乘积恰为 $1$，式 (8.1) 给 $g^{(3)}=6$。另一方面 $I_i/d_i=|Z|^2$ 对三路完全相同，标准正则复高斯的 $|Z|^2$ 是均值为 $1$ 的指数变量，其三阶矩为 $\int_0^\infty t^3e^{-t}\,dt=3!=6$。这给出不靠三阶配对公式的核对。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 每一对的 $g^{(2)}=1+(2/5)^2=29/25$。$|B|=(2/5)^3=8/125$，因此 $2\operatorname{Re}B=2(8/125)\cos(\pi/3)=8/125$，是归一化三重中心矩。式 (8.1) 给
$$
g^{(3)}=1+3(4/25)+8/125=193/125.
$$
改取 $-\pi/3$ 后，闭合乘积变为共轭，但上述所有实强度量都不变。可选 $\gamma_{12}=\gamma_{23}=2/5$、$\gamma_{31}=(2/5)e^{i\pi/3}$，反向条目取共轭，主对角均取 $1$。每行非对角项的模长和是 $4/5<1$；由 Hermitian 矩阵的对角占优（或逐项用 $2|v_i v_j|\le |v_i|^2+|v_j|^2$），二次型至少为 $\|v\|_2^2/5$，故正定。于是它可作为正则复高斯模型的归一化相干矩阵；换成共轭也仍正定。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 式 (8.3) 在 $r=4/5$ 时是
$$
\det\Gamma=1-3r^2+2r^3\cos\Phi
          =-\frac{23}{25}+\frac{128}{125}\cos\Phi .
$$
半正定要求这个值非负，即 $\cos\Phi\ge115/128$。反过来取 $\gamma_{12}=\gamma_{23}=r,\ \gamma_{31}=re^{i\Phi}$，填上共轭反向项和单位对角。前两站的主块 $A=\begin{pmatrix}1&r\\r&1\end{pmatrix}$ 正定。若剩余列写作 $v$，则把对应的二次型配方，可知全矩阵半正定当且仅当 $1-v^*A^{-1}v\ge0$；该数等于 $\det\Gamma/\det A$（消去主块即可见）。由于 $\det A>0$，所给余弦条件恰好使这一数非负，也就给出所要求的可实现相干矩阵。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 归一化成对协方差由 $4/25$ 缩为 $(4/25)/4=1/25$，故三个相关值都为 $26/25$。三重中心矩由 $8/125$ 缩为 $(8/125)/16=1/250$。再从中心化量展开，
$$
\frac{\mathbb E(\bar I_1\bar I_2\bar I_3)}{d_1d_2d_3}
=1+3/25+1/250=281/250 .
$$
平均强度不再是单次复高斯振幅模平方，从原三路 $\gamma$ 直接代瞬时式将漏掉独立平均的两种缩放；若只按成对测得的 $1/25$ 换一个共同模长，立方项的缩放也不会自动变成正确的 $1/16$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 对第 $m$ 次重复，令
$$
Y_m=\prod_{i=1}^3\bigl(I_i^{(m)}/d_i-1\bigr),\qquad
\widehat c=\frac1{2|B|M}\sum_{m=1}^M Y_m.
$$
由式 (8.2)，$\mathbb E Y_m=2|B|\cos\Phi$，故估计无偏。每个强度是高斯实、虚部的平方和，所有有限阶矩存在；用 Hölder 不等式，
$$
\mathbb E Y_m^2\le
\prod_{i=1}^3\left(\mathbb E|I_i/d_i-1|^6\right)^{1/3}<\infty .
$$
独立重复给 $\operatorname{Var}(\widehat c)=\operatorname{Var}(Y_1)/(4|B|^2M)$，所以任意 $\delta>0$ 都有
$$
\mathbb P\bigl(|\widehat c-\cos\Phi|\ge\delta\bigr)
\le\frac{\operatorname{Var}(Y_1)}{4|B|^2M\delta^2}.
$$
可见将三重中心矩换算成余弦必须除以 $2|B|$；当这个乘积模接近零，即使原始矩的误差较小，换算也会放大它。这里没有提供一种消除共轭歧义的估计量。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 在给定两模态基上，相干矩阵为 $\begin{pmatrix}4&1\\1&1\end{pmatrix}$。迹为 $5$，行列式为 $3$，故特征值为 $(5+\sqrt{13})/2,(5-\sqrt{13})/2$。总强度为 $5$，首模占比 $(5+\sqrt{13})/10$。原基中的 $4/5$ 是第一坐标所占份额，不是相干矩阵对角化以后的首模份额。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 投影 $P$ 在原基上的矩阵为 $\operatorname{diag}(1,0)$，故输出 $PKP^*=\operatorname{diag}(4,0)$。因此输出总强度为 $4$，首模占比为 $1$。这份占比高于原来的 $(5+\sqrt{13})/10$，但首模绝对强度 $4$ 反而低于原来的 $(5+\sqrt{13})/2$。不能只以归一化占比断定实际留下了更多光。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** $(UE)(x)=e^{i\phi(x)}E(x)$，所以输出相干核为 $e^{i(\phi(x)-\phi(y))}W(x,y)$。对角处因子为 $1$，从平方模也直接知 $I_{\rm out}=I$。乘 $e^{i\phi}$ 是酉算子，其逆为乘共轭相位，输出相干算子 $UKU^*$ 与原算子酉等价，正特征值与重数不变。模态形状和核的非对角相位可以改变。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 若两场独立且各自均值零，则从任意一对测试函数得到的异场系数的二阶交叉项分解为两个零均值的乘积，故相加后的核只剩两份原核之和。对确定性的两个正交单位形状 $u_1,u_2$，场固定为 $u_1+u_2$，原始二阶矩为这个向量的外积；在原基上矩阵全是 $1$，秩为一，特征值 $2,0$。单独两份核的和是单位矩阵，并不等于实际的和场核，因为此处交叉项不会平均为零。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 对投影 $P$，取其像空间的正交归一基并用（9.2）逐个计算系数方差，求和后得 $\mathbb E\|PE\|^2=\sum_j\lambda_j\|P\psi_j\|^2$。令 $a_j=\|P\psi_j\|^2$，则 $0\le a_j\le1$，且 $\sum_j a_j\le\operatorname{rank}P\le m$（将 $\psi_j$ 补为完备基后用 Parseval）。按 $\lambda_j$ 非增排列，若 $m\ge1$ 且有至少 $m$ 个正特征值，
$$
\sum_j\lambda_j a_j
\le\sum_{j\le m}\lambda_j a_j+\lambda_m\left(m-\sum_{j\le m}a_j\right)
\le\sum_{j\le m}\lambda_j .
$$
若正特征值不足 $m$，由 $a_j\le1$ 得同样结论；若 $m=0$，投影为零。用最大的模态投影时上界取到。又 $\|E-PE\|^2=\|E\|^2-\|PE\|^2$，减去所捕获的最大能量即得所需的最小残差。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**10.1** 代 $\ell=2s$ 得 $D_\ell=N_{\rm eff}=\sqrt2$。第一模态的强度份额为 $2/(1+\sqrt2)$，其形状中高斯指数系数 $\beta=\sqrt2/(4s^2)$。第一个量是逆平方份额之和，第二个量是一个不超过一的功率比例，第三个量具有长度的平方倒数单位，描述主模的横向宽度；它们的计算虽共享 $D_\ell$，所量对象不同。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**10.2** 将（10.1）的前一个高斯因子与 $\sqrt{I(x)I(y)}$ 抵消，得到 $e^{-(x-y)^2/(2\ell^2)}$。令其为 $1/2$，得 $|x-y|=\ell\sqrt{2\log2}$。在两点有相同间距时，同时远离中心只会降低绝对光强和绝对核值，归一化互相干度不变。这依赖本模型的因子分解，并非任意光场的性质。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**10.3** 令 $\epsilon=s/\ell$。$\epsilon\to0$ 时 $D_\ell=\sqrt{1+4\epsilon^2}=1+2\epsilon^2+O(\epsilon^4)$，因此首模份额 $2/(1+D_\ell)=1-\epsilon^2+O(\epsilon^4)$，有效数趋一。反过来 $\ell/s\to0$ 时 $D_\ell\sim2s/\ell\to\infty$，首模份额 $2/(1+D_\ell)\sim\ell/s$ 趋零。有效数是规模量，能够在每个输入仍然有有限总强度时趋于很大。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**10.4** 输出核相当于把原核乘上 $e^{-(x^2+y^2)/(4t^2)}$，所以 $s_{\rm out}^{-2}=s^{-2}+t^{-2}$，而相干因子中只含差 $x-y$，故 $\ell_{\rm out}=\ell$。峰值 $I_0$ 不变，总强度比是 $s_{\rm out}/s<1$。由于 $s_{\rm out}$ 变小，$D_{\rm out}$ 变小，首模归一化份额 $2/(1+D_{\rm out})$ 增大。若 $\ell=s,t=s$，份额从 $2/(1+\sqrt5)$ 升到 $2/(1+\sqrt3)$，而总强度降为原来的 $1/\sqrt2$。掩模提高的是相对份额，不是透过的总光量。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**10.5** $p_j^2\le p_{\max}p_j$，求和得 $Q\le p_{\max}$。另一方面至少有一项 $p_{\max}^2$ 计入非负和 $Q$，故 $p_{\max}\le\sqrt Q$。取 $D=D_\ell\ge1$，模型中 $Q=1/D,\ p_{\max}=2/(1+D)$。左界等价于 $1+D\le2D$，右界等价于 $2\sqrt D\le1+D$（即 $(\sqrt D-1)^2\ge0$）。只有形式上的完全相干极限 $D=1$ 使这两个界同时等号。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 入射 $A=1,B=0$，$C=1/4+1/4=1/2$，$\Delta=1/2$。式 (11.4) 给 $A_\tau=1+4(1/2)=3$，$B_\tau=2(1/2)=1$，$C_\tau=1/2$。所以 $s_\tau=\sqrt3$、$\ell_\tau=\sqrt{3/(1/2-1/4)}=2\sqrt3$；还原的相位为 $(B_\tau/A_\tau)uv$，二次相位系数是 $1/3$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 入射 $A=1,B=-1/2,C=1/4+1/4=1/2$。在 $\tau=1$，$A_\tau=1-1+1/2=1/2$，$B_\tau=-1/2+1/2=0$。行列式始终为 $1/4$，所以有效模态数 $2\sqrt\Delta=1$，恰为单模态。位置宽度缩小是入射二次相位造成的会聚，不是模态数小于一。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** $\Delta=4\cdot2-2^2=4$，把数字代入 (11.5) 得
$$
W(u+v/2,u-v/2)=\frac{T}{\sqrt{8\pi}}\exp[-u^2/8-v^2/2+iuv/2].
$$
其中二次相位系数为 $1/2$。强度包络贡献的 $v^2$ 系数是 $1/(8A')=1/32$，其余 $15/32$ 来自遇到两点间距时的相干衰减，故 $\ell'=\sqrt{16/15}$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 直接算 $K_\tau U_\tau\psi_j=U_\tau K_0U_\tau^*U_\tau\psi_j=U_\tau K_0\psi_j=\lambda_j U_\tau\psi_j$，酉性给 $\|U_\tau\psi_j\|=1$。如果反向从 $K_\tau$ 的同特征值模态出发，$U_\tau^*$ 将它送回 $K_0$ 的特征空间，所以 $U_\tau$ 在两特征空间之间给出线性双射，重数也保持。论证中没有用高斯公式。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 核多乘 $e^{ip_0v}$，所以 (11.1) 变成 $\mathcal W_0(u,p-p_0)$，频率均值移到 $p_0$、位置均值仍是零。自由剪切再给 $(\mathbb E u,\mathbb E p)=(\tau p_0,p_0)$。最初的平移不改中心协方差，后续自由剪切也与原实验使用同一个矩阵，故相对未倾斜实验，传播后的中心协方差完全相同。与二次相位不同，这里只整体偏移角度，并未给不同位置添加不同倾斜。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $B_{\rm L}=0-(1/2)4=-2$，$C_{\rm L}=1+(1/4)4=2$，$\Delta=4$。腰面在 $\tau_*=2/2=1$，位置方差为 $4/2=2$。后焦在 $\tau_f=2$，方差 $C/c^2=4$，不是同一位置。两面都经历无损剪切，首模份额均为 $2/(1+2\sqrt4)=2/5$，有效模态数均为四。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** $B_{\rm L}=1-2c$，非零正向腰面需且仅需 $c>1/2$；等号时最窄处已在透镜面。取 $c=1$，有 $B_{\rm L}=-1$、$C_{\rm L}=1-2+2=1$，所以 $\tau_*=1$ 与 $\tau_f=1$ 重合，也满足 $C=cB$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** $A=2$，$B=(12-6-6)/4=0$，$C=(6-6+2)/2=1$，所以协方差为对角矩阵 $\operatorname{diag}(2,1)$，$\Delta=2$。相干长度 $\ell=\sqrt{2/(2-1/4)}=\sqrt{8/7}$，首模份额 $2/(1+2\sqrt2)$。由这组系数回代 $A(\tau)=2+\tau^2$，三张屏正好得到 $2,3,6$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 两束光的 $C$ 均为一，故后焦位置方差均为四；中心均为零、总强度相同的高斯强度分布只由方差决定，此处不能区分。但行列式分别为一与四，首模份额分别为 $2/3$、$2/5$，有效模态数是二与四。测得同一焦面宽度只说明角频率边缘分布相同，不说明整个相干核相同。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** $A=1$，$4A_1-A_2-3A_0=44/10-14/10-30/10=0$，所以 $B=0$；而 $C=(14/10-22/10+10/10)/2=1/10$。这是正定的对角协方差，但 $\Delta=1/10<1/4$。按 (11.3) 反推会要求 $s^2/\ell^2<0$，没有这种精确的 Gaussian–Schell 相干核，不能只凭协方差正定予以接受。

</div>


## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** （13.1）给变换 $(1+3s)^{-1}(1+s)^{-1}$，（13.3）给前三个累积量 $4,10,56$。两个独立指数变量分别乘 $3$ 与 $1$ 后密度为 $e^{-x/3}/3$ 与 $e^{-x}$（$x\ge0$）。对 $q>0$，卷积为
$$
\frac13\int_0^q e^{-x/3}e^{-(q-x)}\,dx
=\tfrac12(e^{-q/3}-e^{-q}),
$$
负半轴上为零。这与两个等亮模的 Gamma 密度不同。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 一级时的密度为 $\lambda^{-1}e^{-q/\lambda}$，$q>0$。若 $r$ 级的密度为 $q^{r-1}e^{-q/\lambda}/(\lambda^r(r-1)!)$，再和一级卷积，则指数因子可提出为 $e^{-q/\lambda}$，留下 $\int_0^q x^{r-1}\,dx=q^r/r$，于是 $r+1$ 级也满足对应公式。归纳得到 Gamma 分布，形状参数 $r$、尺度参数 $\lambda$，所求密度在 $q\le0$ 可取零。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 第二组谱 $(4,1,1)$ 有 $s_m=4^m+2$。其 $m$ 次根趋于 $4$，再除以 $4^m$，极限是一，故最大值重数为一。扣去 $4^m$ 后，剩下的所有幂和都是 $2$，$m$ 次根趋于一，且除以 $1^m$ 后恒为二。故剩下的特征值为一且重数二；再扣去它们后幂和全为零。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** $\sum_j\lambda_j^m=L^m/(1-b^m)$，所以 $\kappa_m=(m-1)!L^m/(1-b^m)$。有效模数为 $(1-b^2)/(1-b)^2=(1+b)/(1-b)$。自然耦合同一组指数变量的 $Q_J$、$Q$，对 $s\ge0$ 用 $e^{-sx}$ 在 $x\ge0$ 上的 Lipschitz 常数 $s$，得
$$
0\le\mathbb E e^{-sQ_J}-\mathbb E e^{-sQ}
\le s\,\mathbb E(Q-Q_J)=\frac{sLb^J}{1-b}.
$$
这个当前截断的界随 $J$ 指数减小。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 均匀相位给零均值且 $\mathbb E e^{2i\Theta}=0$；其模恒为一。故相干算子为 $\lambda$ 乘向 $\operatorname{span}\{\psi\}$ 的正交投影，与 $E'=\sqrt{\lambda}Z\psi$（$Z$ 标准正则复高斯）的相干算子相同。前者的 $Q$ 恒为 $\lambda$，后者的 $Q$ 为均值 $\lambda$ 的指数变量。相同的二阶信息没有决定前者的高阶统计；指数和的结论需要正则之外的高斯假设。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 计数的几何分布给零计数概率 $(1+\mu)^{-1}$，而（14.3）给均值 $\mu$ 和方差 $\mu+\mu^2$。故 Fano 因子为 $1+\mu$。同均值 Poisson 的 Fano 因子为一，零计数概率为 $e^{-\mu}<(1+\mu)^{-1}$，因为 $e^\mu>1+\mu$ 对 $\mu>0$ 成立。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 每个模态平均为 $m/r$，故零计数概率是 $(1+m/r)^{-r}\to e^{-m}$。条件 Poisson 参数的方差为 $r(m/r)^2=m^2/r$，均值已知就是 $m$。定理 14.2 的耦合界给 $d_{\rm TV}\le m/\sqrt r$（也可与一取较小值）；它同时控制全部计数事件，而非只控制零计数。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 有效模数为 $3\cdot6/9=2$。从 $\eta_1\eta_2\operatorname{Var}Q=9$、$\eta_1\mathbb E Q=3$、$\eta_2\mathbb E Q=6$ 得 $\eta_2=2\eta_1$，所以 $\eta_1^2\operatorname{Var}Q=9/2$、$\eta_2^2\operatorname{Var}Q=18$。各自方差按（14.3）还需加上其计数均值，分别是 $15/2,24$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 由（14.1）取 $z=0$，零计数概率分别是 $1/(4\cdot4)=1/16$ 与 $1/(5\cdot2\cdot2)=1/20$。阶乘累积量为 $2\sum_j\lambda_j^3$，所以第三阶分别为 $108$ 与 $132$。两种谱的和均为 $6$、平方和均为 $18$，故计数均值都是 $6$，方差都是 $6+18=24$。无论比较零计数概率还是第三阶阶乘累积量，都立即发现完整分布不同。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 记含暗计数的读数为 $Y_j=N_j+D_j$。均值、方差分别变为 $\mathbb E N_j+d_j,\operatorname{Var}N_j+d_j$，因为独立 Poisson 暗计数两者都为 $d_j$。两个通道的协方差仍是 $\eta_1\eta_2\operatorname{Var}Q$，所有额外交叉项由独立性消失。故对正的曝光方差，修正后用
$$
n_{\mathrm{eff}}=
\frac{(\mathbb E Y_1-d_1)(\mathbb E Y_2-d_2)}{\operatorname{Cov}(Y_1,Y_2)}.
$$
未知暗计数时，未经扣除的边缘均值不能直接替代分子中的理想均值。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**习题 15.1 解。** 由式（15.2），$\kappa_1=2+3=5$，$\kappa_2=2^2+2\cdot2\cdot3=16$，$\kappa_3=2\cdot2^3+6\cdot2^2\cdot3=88$。其中方差里的十二来自确定振幅与随机场的交叉项，而不是确定强度自身起伏；若 $m=0$，只剩热模的四。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**习题 15.2 解。** 第一种将固定能量四放在零模，变换为 $e^{4t}/(1-t)$，均值五、方差一，曝光恒为 $4+|Z|^2\ge4$。第二种固定能量进入正模，变换是 $\exp[4t/(1-t)]/(1-t)$，均值仍五、方差为 $1+2\cdot4=9$。此时曝光为 $|2+Z|^2$，复高斯密度在 $-2$ 附近为正，故任意小的正曝光阈值都有正概率落低于它，无法有正的确定下界。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**习题 15.3 解。** 两份曝光均值各为 $(2+3)/2=5/2$。公共部分方差 $\lambda^2/4=1$，干涉部分方差 $\lambda |a|^2/2=3$；它们的协方差为零，因为将 $Z$ 换成 $-Z$ 只改变一次项的符号。故两个曝光的方差各为四，而交叉协方差为 $1-3=-2$。计数在给定场时各有等于曝光的条件均值与方差，且条件协方差为零。由全方差与全协方差，均值保留 $5/2$，两方差增为 $4+5/2=13/2$，交叉协方差仍为 $-2$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**习题 15.4 解。** 圆高斯噪声在任何幺正换基下分布不变，若两份相干向量同模，可用幺正矩阵把一份换成另一份，范数读数因此同分布。式（15.1）也明确给 $M_Q(t)=(1-\lambda t)^{-n}\exp[t r/(1-\lambda t)]$，只依赖 $r$。方差均值比为 $(n\lambda^2+2\lambda r)/(n\lambda+r)$；它是连续曝光的比值，不是已经包含散粒计数项的读数。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**习题 15.5 解。** 令 $a=v^*m,\ b=w^*m,\ c=v^*Kw$，在式（15.3）取 $P=vv^*,B=ww^*$，迹项是 $|c|^2$，相干项是 $2\operatorname{Re}(\overline a\,cb)$。若 $c=0$，两投影的中心化复振幅既有普通交叉协方差零，也因圆对称复高斯而有不共轭的配对期望零。展开两项就知各实、虚分量的交叉协方差全零，联合实高斯性使两组独立。加各自常数再取平方模保留独立性。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**习题 16.1 解。** $1-2t$ 的一次系数是二，即 $d_2=2/2=1$；二次系数三给 $r_2=3$。$1-t$ 的一次系数三给 $d_1=3$，无二次项，故 $r_1=0$。常数五给 $r_0=5$。对数导数在零取值为 $5+2+3+3=13$，就是均值；再微分一次在零取值为 $4+12+3=19$，即方差。也可按第十五章写作热方差 $2^2+3\cdot1^2=7$ 加干涉方差 $2\cdot2\cdot3=12$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**习题 16.2 解。** 两模型的有效特征值均为 $\eta\lambda=2$、有效相干能量均为 $\eta r=3$，且重数同为一、无常项，因此计数生成函数相同。不计效率之前，第一份曝光均值为 $2+3=5$，第二份为 $1+3/2=5/2$。第二份效率是第一份的两倍，恰好填平了这段尺度差。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**习题 16.3 解。** $b\ge0$、$r_0\ge0$，所以 $b+2r_0=6$ 给 $0\le r_0\le3$。有零协方差方向时，每个这样的值都可通过选择该方向的相干振幅模 $\sqrt{r_0}$、暗本底 $b=6-2r_0$ 实现，并保持其余模不变。如果 $K$ 正定，则没有零空间分量，$r_0$ 必为零，常项六全来自暗本底。方差不依赖这一常量拆法，但完整分布也只能看到它们的和。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**习题 16.4 解。** 位移单模的均值五、方差十六。对中心双模需 $\lambda_1+\lambda_2=5$、$\lambda_1^2+\lambda_2^2=16$，即 $\lambda_1\lambda_2=9/2$。两个正根为 $(5+\sqrt7)/2$ 和 $(5-\sqrt7)/2$。中心双模的第三阶累积量为 $2(\lambda_1^3+\lambda_2^3)=2[125-3(9/2)5]=115$；位移单模由式（15.2）是 $16+72=88$。它们不可能同分布；完整分布还能按定理 16.1 直接看出一个双极点与两个单极点的差别。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**习题 16.5 解。** 全方差将计数方差减去条件散粒项后剩下 $\eta^2\operatorname{Var}Q$，所以 $M,V$ 正是曝光均值、方差。单正模给 $M=\lambda+r$、$V=\lambda^2+2\lambda r=M^2-r^2$。因 $r\ge0$，必须取 $r=\sqrt{M^2-V}$、$\lambda=M-\sqrt{M^2-V}$；另一根要 $r<0$（当 $r=0$ 两根重合）。模型的可行范围为 $M>0$ 且 $0<V\le M^2$：正方差保证 $\lambda>0$，上界保证根号为实数。边界 $V=M^2$ 恰是无相干位移。

</div>
