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

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**习题 17.1 解。** $a_n=e^{-\lambda_0}\lambda_0^n$。设 $v=(1,\lambda_0,\ldots,\lambda_0^r)^T$，则 $H_r=e^{-\lambda_0}vv^T$，$K_r=e^{-\lambda_0}\lambda_0 vv^T$。因为 $v$ 的首分量为一、两个前因子都正，二者对任何 $r\ge0$ 都恰为秩一。相邻的三个矩是同一等比列的三项，所以对任何 $n\ge0$ 都取等。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**习题 17.2 解。** 若零强度的概率为 $q\in(0,1)$，则 $a_0=q+(1-q)e^{-c}$，而 $a_n=(1-q)e^{-c}c^n$ 对 $n\ge1$ 成立。故 $a_0a_2-a_1^2=q(1-q)e^{-c}c^2>0$。对 $n\ge1$，参与比较的三项都来自同一等比列，行列式为零。等号只表示给测度乘上 $\lambda^n$ 后剩下一个支持点；它看不到已被消去的零强度成分。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**习题 17.3 解。** 若其混合测度 $\mu$ 在 $(0,\infty)$ 上有正质量，则对于任何有限整数 $n\ge0$，泊松概率 $e^{-\lambda}\lambda^n/n!$ 在这段半轴上严格为正，积分必为正，不能在任意大格子处消失。若 $\mu$ 在 $(0,\infty)$ 上没有质量，则全部质量在零，理想计数必为零，和至少一个正整数格有概率矛盾。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**习题 17.4 解。** $\mathbb EN=2/5$，$\mathbb EN^2=4/5$，方差为 $16/25$，故 $\operatorname{Var}N-\mathbb EN=6/25>0$，没有被均值—方差条件排除。但 $a_1=a_3=0$ 而 $a_2=2/5$，式（17.3）在 $n=1$ 失败。两个条件都只是必要条件；通过较粗的一项完全不保证通过另一项。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**习题 17.5 解。** 把 $N$ 写成 $m$ 个独立 Bernoulli 变量之和，得到均值 $m\eta$、方差 $m\eta(1-\eta)$，二者相减为 $-m\eta^2$。对题中正 $\eta$ 它严格为负，不可能等于一个强度变量的方差。若 $\eta=0$，计数恒零，可由固定强度零产生，否定结论失效。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** $M$ 是独立的 $\operatorname{Bin}(m,\eta)$ 与 $\operatorname{Pois}(b)$ 之和，故均值为 $m\eta+b$，方差为 $m\eta(1-\eta)+b$。因此 $K_2(M)=-m\eta^2$，而 $g^{(2)}(M)=1-m\eta^2/(m\eta+b)^2$。负的 $K_2$ 直接违背混合泊松所需的非负强度方差；归一化的 $g^{(2)}<1$ 是同一个判据，但偏离一的幅度会随着暗计数增加而减小。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 条件 $N=n$ 下，乘积 $N'_1N'_2$ 枚举每个进入第一路的事件与每个进入第二路的事件组成的有序对。同一个事件不能进入两路，故有 $n(n-1)$ 个候选对，每一对出现概率为 $\eta_1\eta_2$。取期望再减去均值之积，得 $\eta_1\eta_2(\mathbb E[N(N-1)]-(\mathbb EN)^2)$。两路独立暗计数带来的三个额外交叉协方差都为零，故该式也是 $\operatorname{Cov}(M_1,M_2)$。$N=m$ 时结果为 $-m\eta_1\eta_2$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 在 $b=\eta$ 时，式（18.3）等于强度零和强度 $3\eta$ 的混合，权重分别为 $q$ 和 $1-q$。一般地，令 $u=b-\eta,\ v=b+2\eta$，$A=qe^{-u},\,B=(1-q)e^{-v}$。零处展开给 $a_j=Au^j+Bv^j$，直接相乘消去同一成分的项，得到
$$
a_1a_3-a_2^2=AB(uv^3+vu^3-2u^2v^2)=ABuv(u-v)^2.
$$
若 $b<\eta$，则 $u<0<v$ 且 $u-v=-3\eta\ne0$，所以此式严格为负。对这份具体理想计数律，$b=\eta$ 正是暗计数掩盖该证书的临界值，也是记录数开始成为混合泊松的临界值。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 除去暗计数生成函数后，令 $w=1-\eta+\eta z$，得到 $G_N(w)=r+(1-r)e^{(w-1)c/\eta}$。在实区间得到的等式扩张为整个单位圆盘的解析等式，给 $p_0=r+(1-r)e^{-c/\eta}$ 和 $p_n=(1-r)e^{-c/\eta}(c/\eta)^n/n!$（$n\ge1$）。它是强度 $0,c/\eta$、权重 $r,1-r$ 的混合。支持不低于 $b$ 保证变换后的两个强度非负，才能把右侧解释为计数生成函数，而不是仅有形式上的指数表达。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 令 $w=1-\eta+\eta z$，式（18.1）无暗计数因子，因而在 $1-\eta<w<1$ 有 $G_N(w)=e^{(\lambda/\eta)(w-1)}$。同为单位圆盘上的解析函数，恒等定理使此式确定全部概率，唯一理想律是 $\operatorname{Pois}(\lambda/\eta)$。所以无论实际效率是哪一个，理想计数都可看成固定强度的混合泊松；但不同效率对应不同均值 $\lambda/\eta$，记录数本身不能把它们区分开。

</div>

## 第十九章

[返回本章习题](19_correlated_closure_phase_noise_and_profiled_likelihood.md#习题)。

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** $z=\epsilon/\mu=\mathrm i/4$，取 $\rho=1/4$，线性近似为 $1/4$ 弧度，式 (19.1) 的上界为 $(1/16)/(2\cdot3/4)=1/24$。真实局部相位为 $\arctan(1/4)$。利用
$$
x-\arctan x=\int_0^x \frac{t^2}{1+t^2}\,dt\qquad(x>0)
$$
得到误差严格小于 $(1/4)^3/3=1/192$。通用的对数余项界量的是复余项的模，未专门利用这一方向的余项中偶数次幂不给相位。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 两只三角形各含两条方差为 $1$ 的边和一条方差 $4$ 的对角线，所以各自方差为 $6$。共享对角线在第一环是 $-1$、在第二环是 $1$，故协方差为 $-4$，完整矩阵为 $\begin{pmatrix}6&-4\\-4&6\end{pmatrix}$。两环和的方差为 $6+6+2(-4)=4$，两环差的方差为 $6+6-2(-4)=20$。前者加总消掉了共用边，后者相减反而让共用边带上系数二。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** $Cr=1$、$C\Sigma C^{\mathsf T}=1+4+9=14$，所以加权平方代价最小为 $1/14$，唯一的最优边残差为
$$
 u_*=\Sigma C^{\mathsf T}/14=(1/14,4/14,9/14)^{\mathsf T}.
$$
验证 $Cu_*=1$，所以 $r-u_*$ 可由台站偏置吸收。算 $u_*^{\mathsf T}\Sigma^{-1}u_*=(1+4+9)/14^2=1/14$；方差大的边分得更大剩余偏差，这并不是在显式修改环观测，而是把同一个闭合残差在边上按其不确定性分摊。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 把三行堆为 $C'$，取 $w=(1,1,-1)^{\mathsf T}$，则 $(C')^{\mathsf T}w=c_1^{\mathsf T}+c_2^{\mathsf T}-c_3^{\mathsf T}=0$，所以 $C'\Sigma(C')^{\mathsf T}w=0$。删第三行显然留下原基；删第一或第二行也能由第三行减去保留的另一基本行恢复它，故任删一行仍是同一闭合空间的基。相关的第三份量不能算独立的新增观测。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 无偏要求权重之和为一，设其为 $(w,1-w)$。方差
$$
5w^2+3(1-w)^2-2w(1-w)=10w^2-8w+3
$$
唯一极小在 $w=2/5$，故权重 $(2/5,3/5)$，方差 $7/5$。直接平均对应 $w=1/2$，方差 $3/2$，稍大。作为校核，用 $\Sigma_{\text{环}}^{-1}\mathbf1$ 的归一化也给相同权重；若去掉 $-1$ 的协方差项，会不同地加权并给错误的方差。

</div>

## 第二十章

[返回本章习题](20_closure_amplitudes_unsigned_incidence_and_gauge.md#习题)。

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 方程为 $a_1+a_2=3,\ a_2+a_3=4,\ a_3+a_1=5$。将第一、三式相加减去第二式得 $2a_1=4$，故 $a_1=2,\ a_2=1,\ a_3=3$。一般将右端替为任何三实数，同一解法都只除以 $2$，给唯一站尺度的对数。所以任意正振幅边比在三角形都能写成两端站尺度的乘积；没有来自边幅度的附加闭合约束。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 按边乘两端尺度，新读数是
$$
 (12\cdot2\cdot1,\ 6\cdot1\cdot3,\ 15\cdot3\cdot4,\ 10\cdot4\cdot2)
  =(24,18,180,80).
$$
原比 $12\cdot15/(6\cdot10)=3$，新比 $24\cdot180/(18\cdot80)=3$。每站贡献一次给分子、一次给分母，这个等式不依赖于选择的具体尺度数值。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 在顶点 $1,2$ 的约束分别为 $u_1+u_2=0,u_2+u_3=0$，所以 $(u_1,u_2,u_3)=(u,-u,u)$。同理顶点 $3,4$ 给 $(v_1,v_2,v_3)=(v,-v,v)$。中心顶点 $0$ 的条件为 $u_1+u_3+v_1+v_3=0$，即 $2u+2v=0$。因此所有指数向量是 $u(1,-1,1,-1,1,-1)$，恰一自由度；共享顶点处的两环要成对抵消，单独一个三角形不行。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 可取
$$
 R_2=\frac{A_1B_2}{B_1A_2},\qquad
 R_3=\frac{A_1B_3}{B_1A_3}.
$$
两个比的每个站在分子和分母各出现一次（若不在该环则都不出现），故均为闭合振幅。在对数空间，第一式中 $A_2$ 的指数为 $-1$，第二式未使用 $A_2$；而 $A_3$ 则给相反的独有性，两个行向量独立。此图 $m=6,n=5,b=1$，振幅闭合空间只有 $2$ 维，它们已是基。由命题 20.1，比较两组正读数时两个比相等恰说明它们可由正站尺度相互变换。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 加边前是连通二分图，$m=n=4$，相位和振幅维数都为一。加 $13$ 后 $m=5$，连通不变但出现奇圈，$b$ 从一变零。相位维数成为 $5-4+1=2$，振幅仍为 $5-4+0=1$。原四边形的交替比仍然有效且非零，故它自己已经生成整个振幅闭合空间；它的新增边指数为零，因此所有闭合指数向量在 $13$ 上都必须是零。也可将站 $1$ 和 $3$ 的指数条件相加，并用站 $2$ 与 $4$ 的条件消掉四外边，剩下两倍的新指数为零。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** $|a|=|b|=1$，圆盘半径为零，所以第三边必须为 $c=ab=(3+4i)/5$。移第二行为首并取 Schur 剩余时，对角两项均为零且 $c-ab=0$，残余矩阵为零，原矩阵秩恰为一。闭合乘积 $ab\bar c=|b|^2=1$，其相位为零（模 $2\pi$）；没有其他可行的第三边或闭合相位。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 圆盘中心 $ab=12i/25$，半径
$$
 \sqrt{(1-9/25)(1-16/25)}=\frac{12}{25}.
$$
对纯实数 $c=t$，约束成为
$$
 t^2+(12/25)^2\le(12/25)^2,
$$
故唯一可能值是 $t=0$。它恰位于圆盘边界；两条已知边的模都小于一，故取该值时相干矩阵秩为二。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 三边等模 $r=3/4$，式 (21.3) 给
$$
 T=\frac{27/16-1}{54/64}=\frac{22}{27}.
$$
故主值角度必须满足 $|\Phi|\le\arccos(22/27)$，这是完整可行角域。由于 $\cos(\pi/3)=1/2<22/27$，该角度不可能。界端对应 $\det R=0$，且残余二阶矩阵对角均为 $7/16>0$，所以残余秩一、原矩阵秩二。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** $a=0$，式 (21.1) 化为 $|c|^2\le1-|b|^2=16/25$，于是 $|c|\le4/5$。例如取 $b=3/5,c=4/5$，矩阵为
$$
 R=\begin{pmatrix}1&0&4/5\\0&1&3/5\\4/5&3/5&1\end{pmatrix}.
$$
前两变量互不相关，第三可构造成它们的实系数组合 $(4/5)A_1+(3/5)A_2$，其强度恰为一。因此该矩阵正半定并达到所求上界，第三变量落在前两者的张成空间内。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 分块消去中间站后，行列式为
$$
 \det R=(1-|a|^2)(1-|b|^2)-|c-ab|^2.
$$
因为 $|a|,|b|<1$，圆盘中心 $c=ab$ 严格可行。减去的平方项非负且唯一在中心消失，故最大值为 $(1-|a|^2)(1-|b|^2)$，唯一最大点为 $c=ab$。这正是剩余两路相干为零的补全，不是说其他可行第三边不存在。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 各叶点间的唯一路径经过中心点1，边反向时要取共轭，所以
$$
 \begin{aligned}
 R^\star_{23}&=r_{21}r_{13}=i/4,\\
 R^\star_{24}&=r_{21}r_{14}=-1/6,\\
 R^\star_{34}&=r_{31}r_{14}=i/6.
 \end{aligned}
$$
三条边模均严格小于一；路径补全的行列式为
$$
 (1-1/4)(1-1/4)(1-1/9)=\tfrac34\cdot\tfrac34\cdot\tfrac89=\tfrac12.
$$
由定理22.1，它是严格正定的唯一最大行列式补全，下三角由共轭对称确定。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 三边的平方模依次为 $1/4,1/9,1/16$，分别产生对角增量 $1/3,1/8,1/15$。故对角元为 $4/3,35/24,143/120,16/15$。上三角边元素分别为 $-2/3,-3i/8,4/15$；非边位置均为零。合并得到
$$
 J=\begin{pmatrix}
 4/3&-2/3&0&0\\
 -2/3&35/24&-3i/8&0\\
 0&3i/8&143/120&4/15\\
 0&0&4/15&16/15
 \end{pmatrix}.
$$
最后一条边原相干为负实数，因此逆矩阵边元为正实数 $4/15$，并不要求所有边元为负数。矩阵下三角为上三角的共轭。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 圆盘中心为 $1/4$、半径为 $3/4$；三个实数值都落在允许区间 $[-1/2,1]$，因此均可行。行列式为
$$
 \det R=9/16-|c-1/4|^2.
$$
依次代入 $c=0,1/4,1$ 得 $1/2,9/16,0$。中间的 $1/4$ 是最大行列式点，与沿两条边相乘一致，且在所有可行补全中唯一。$c=1$ 达到圆盘边界，首尾两点完全相干，故矩阵奇异但仍正半定。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 删去该边后树成为两个连通分量 $V_1,V_2$。取 $i\in V_1$、$j\in V_2$，原树上唯一路径必穿过被删边，因此路径乘积必含一个零因子，故 $R^\star_{ij}=0$。同一分量内部的路径不穿过该边，乘积值与本分量独立补全相同。所以按分量重排坐标后
$$
 R^\star=\operatorname{diag}(R_1^\star,R_2^\star),
 \qquad\det R^\star=\det R_1^\star\det R_2^\star.
$$
这也等于 (22.2) 中将被删边因子 $1-0=1$ 省去的结果。这里得到的是两个场块在二阶意义下不相关，而非无条件的统计独立。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 相干矩阵的变换方向为 $R'_{ij}=e^{i(\theta_j-\theta_i)}R_{ij}$。沿路径乘积，各中间点相位指数前后抵消，留下
$$
 \prod_{h=0}^{m-1}r'_{v_hv_{h+1}}
 =e^{i(\theta_j-\theta_i)}\prod_{h=0}^{m-1}r_{v_hv_{h+1}}
 =e^{i(\theta_j-\theta_i)}R^\star_{ij}.
$$
因此新路径补全恰为原矩阵的酉合同。所有边模长保持不变，故新最大行列式仍为 $\prod_{\{u,v\}\in E}(1-|r_{uv}|^2)$；等价地，酉合同本身就保留行列式。局部相位不会改变最大行列式准则。

</div>

## 第二十三章　相交相干团块的拼接、行列式和逆矩阵

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

公共块行列式为 $3/4$，其逆为

$$
A^{-1}=\frac43\begin{pmatrix}1&-1/2\\-1/2&1\end{pmatrix}.
$$

从而 $P=1-B^*A^{-1}B=2/3$，$Q=2/3$；最优交叉项

$$
R_{34}^\star=B^*A^{-1}C=(1/2)(-2/3)(1/2)=-1/6.
$$

完整矩阵正定，行列式为 $\det A\cdot P Q=(3/4)(2/3)^2=1/3$。两个消去公共空间后的剩余方差都为 $2/3$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

公共块为一、其逆也为一，故

$$
F^\star=\overline{i/3}(1/2)=-i/6,\qquad
P=1-1/9=8/9,\quad Q=1-1/4=3/4.
$$

最大行列式是 $(8/9)(3/4)=2/3$。逆矩阵的两个非公共点之间的元素为零，因两者的剩余交叉相干为零，亦可直接由定理23.3 的二次型读出。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

当 $F=0$ 时，$H=F-F^\star=1/6$，消去公共后的矩阵为

$$
\begin{pmatrix}2/3&1/6\\1/6&2/3\end{pmatrix}.
$$

其两个本征值是 $5/6,1/2$，均正。因此完整矩阵正定，行列式

$$
\det R=\frac34\left(\frac49-\frac1{36}\right)=\frac5{16}.
$$

该值小于最优的 $1/3$，相差 $1/48$。把未测边都填零虽然有时可行，却一般不是最大行列式选择。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

在 $\mathbb C^3$ 的标准正交基 $(e_1,e_2,e_3)$ 中取

$$
s_1=s_2=e_1,\qquad u_3=\tfrac12 e_1+\tfrac{\sqrt3}2 e_2,\qquad
v_4=\tfrac i2e_1+\tfrac{\sqrt3}2 e_3.
$$

按内积对第二变量线性的约定，已知边和各单位对角元均满足，且未知边可取 $\langle u_3,v_4\rangle=i/4$。公共块的零空间含 $(1,-1)$，将此向量向全指标空间扩为 $(1,-1,0,0)$，对任意正半定补全其二次型为零，所以它也在完整矩阵的零空间中（由正半定谱分解）。因此任何可行补全都奇异，行列式为零。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

第二个团块与其前面的并集相交于 $\{2,3\}$，包含在第一块；第三块相交于 $\{3,4\}$，包含在第二块。每块都增加新点，符合条件。三个单位对角、非对角为 $1/2$ 的三阶矩阵具有本征值 $2,1/2,1/2$，各行列式为 $1/2$。公共二阶矩阵行列式均为 $3/4$。所以

$$
\det R^\star=\frac{(1/2)^3}{(3/4)^2}=\frac29.
$$

在同一个团块中出现的指标对都满足两者差不超过二，其中差为一或二的所有对又确实出现过。非对角上三角中一定为零的逆矩阵位置为 $(1,4),(1,5),(2,5)$。

</div>

## 第二十四章　四点闭环的相干圆盘交集与闭合相位

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

等模条件给出

$$
|\sin(\Phi/2)|\le\frac{1-9/16}{9/16}=\frac79.
$$

因此主值区间为 $[-2\arcsin(7/9),2\arcsin(7/9)]$。取 $\Phi=\pi$ 时左边为一，大于 $7/9$，故不存在正半定补全。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

两个中心均为 $1/4$，半径均为 $3/4$，故 $x=0$ 严格在内部。公共块 $A_0$ 为二阶单位矩阵，$B=(1/2,1/2)^\mathsf T$、$C=(-1/2,-1/2)^\mathsf T$。于是

$$
y^\star(0)=B^*C=-1/2,\qquad
1-B^*B=1-C^*C=1/2.
$$

完整矩阵在该 $x$ 下正定，行列式为 $1\cdot(1/2)^2=1/4$。这里最大性只针对已经固定 $x=0$ 的补全。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

中心分别为 $12i/25,-12i/25$，半径均是

$$
\sqrt{(16/25)(9/25)}=12/25.
$$

故中心距 $24/25$ 恰等于半径和，切点为 $x=0$。公共矩阵为单位矩阵，公共列向量

$$
B=(3/5,-4i/5)^\mathsf T,\qquad C=(-4i/5,3/5)^\mathsf T
$$

长度均为一且 $B^*C=0$。取 $y=0$，将指标按 $(1,3,2,4)$ 排列，完整矩阵就是

$$
\begin{pmatrix}\operatorname{Id}&D\\D^*&D^*D\end{pmatrix},
\qquad D=(B\ \ C).
$$

它等于 $(\operatorname{Id}\ \ D)^*(\operatorname{Id}\ \ D)$，这里第一项的星号作用于横向分块的整矩阵。因此完整矩阵正半定且秩恰为二（横向矩阵含二阶单位块）。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

此时两个中心为 $1/2,-1/2$，半径均为 $1/2$，唯一公共点 $x=0$。以指标 $(1,3)$ 为公共集合，两个列向量分别为

$$
B=(1,1)^\mathsf T/\sqrt2,\qquad C=(-1,1)^\mathsf T/\sqrt2.
$$

它们是标准正交的两个单位向量，所以两侧剩余均为零，取 $y=B^*C=0$ 给出正半定矩阵；其形式同上一题，秩恰为二。这是可行但奇异的临界情形。而 $\eta=3/4>1/\sqrt2$ 且 $\Phi=\pi$ 时，圆盘完全分离，无正半定补全。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

由定理24.2，$h=x=y=(\sqrt3-1)/2$。行列式公式为 $(1-h)^2((1+h)^2-1)$。计算

$$
(1-h)^2=3-\tfrac32\sqrt3,\qquad
(1+h)^2-1=\tfrac12\sqrt3,
$$

所以最优行列式是 $3\sqrt3/2-9/4$。若错误地采用树路径乘积 $h=1/4$，则行列式

$$
(3/4)^2\big((5/4)^2-1\big)=\frac{81}{256}.
$$

最优值约为 $0.348076$，路径乘积补全约为 $0.316406$，严格较小。这也由唯一最大性及 $1/4\ne(\sqrt3-1)/2$ 直接保证，无需依赖小数比较。

</div>

## 第二十五章

[返回第二十五章习题](25_joint_gaussian_intensity_laplace_and_principal_minors.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1 解。** 若 $K$ 对角，对 $d_j=K_{jj}$ 有 $L_K(t)=\prod_j(1+t_jd_j)^{-1}$。当 $d_j>0$ 时该因子是均值 $d_j$ 的指数分布的变换；$d_j=0$ 对应恒零。乘积的唯一性给独立性。反过来，独立性要求每对 $i,j$ 的倒变换等于 $(1+t_i d_i)(1+t_j d_j)$。其 $t_i t_j$ 系数必须是 $d_i d_j$，可是实际公式给 $d_i d_j-|K_{ij}|^2$，只好有 $K_{ij}=0$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2 解。** 二阶主子式为 $1\cdot4-|2e^{i\phi}|^2=0$。所以
$$
 L_K(t_1,t_2)=\frac{1}{1+t_1+4t_2}.
$$
从复场看，方差 $\mathbb E|E_2-2e^{i\phi}E_1|^2=0$，所以几乎必然 $E_2=2e^{i\phi}E_1$、$I_2=4I_1$。加权亮度只有 $(t_1+4t_2)I_1$ 这一份指数噪声；丢失混合系数与两路强度服从一条直线相符。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3 解。** 两个线性系数是 $3-1=2$ 和 $4-1=3$，即 $d_1=2,d_2=3$。混合系数为 $9-3-4+1=3$，这是二阶主子式。于是 $|K_{12}|^2=2\cdot3-3=3$，相干模长为 $\sqrt3$；如果报归一化模 $|K_{12}|/\sqrt{d_1d_2}$，则为 $1/\sqrt2$。四个数不决定复相位。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4 解。** 两矩阵本征值均为 $3,1$，所以 $t_1=t_2=t$ 时都给 $(1+3t)^{-1}(1+t)^{-1}$，总亮度同分布。若只记录第一路，$K_1$ 给均值三、$K_2$ 给均值二。故从总强度有可能辨认模态能量谱，却不能恢复在探测器坐标下的强度联合分布。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5 解。** 两条非对角边的模在每一行之和为 $1/2<1$；由 $2|z_i||z_j|\le |z_i|^2+|z_j|^2$，二次型至少为 $\|z\|^2/2$，故正定。两矩阵有相同的主子式（或者逐次把振幅换成共轭，强度原样保留），所以强度同分布。但原矩阵的三环乘积是 $(1/4)^3e^{i\pi/3}$，共轭后为其非同一的共轭。任一对角酉变换的三个边相位因子相消，不能改变这个乘积。

</div>

## 第二十六章

[返回第二十六章习题](26_cactus_coherence_intensity_and_independent_cycle_reversals.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1 解。** 一阶主子式读出对角，二阶主子式读出每条边的模并且固定非边。选一个根，从根沿树边逐节点确定相位，使每条非零边都成为正实数。由于每个新节点只沿唯一父边接入，不会产生相位冲突。故代表矩阵就是原有对角、正的边模和原有零边；同分布者总可化到同一代表。树中没有需要另外确定方向的闭环。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2 解。** 恒等项是一；六条边各给 $-\rho^2$。取两个互不相交的换位，它们必须分别在两只三角形中。共有 $3\cdot3-2\cdot2=5$ 对，因为只有两条都接中点时才冲突，故贡献 $5\rho^4$。单个长环是一个三环，两个方向给 $2\rho^3\cos\alpha$ 或 $2\rho^3\cos\beta$。每个三环还可以与另一边的非中心边换位组合，贡献同项乘 $-\rho^2$。两个三环共用顶点，不能同时出现在一个排列中；也没有更长简单环。合计
$$
 \det K=1-6\rho^2+5\rho^4
              +2\rho^3(1-\rho^2)(\cos\alpha+\cos\beta).
$$

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3 解。** 第一环为正实数，反向不变；第二环是非实数，有原值、共轭两个选择。所以恰有两个类。整体共轭保持第一环并反转第二环，在两个类之间交换。在这组数据里没有额外超越全局共轭的独立方向歧义；正文两个环都非实时才有四个类。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4 解。** 对角、边模、两组三环实部都不变；唯一会变的是四环，符号为 $(-1)^3=-1$。因此变化量为
$$
 -2\rho^4[\cos(\beta+\alpha)-\cos(\beta-\alpha)]
  =4\rho^4\sin\alpha\sin\beta
  =\frac{\sqrt6}{625}>0.
$$
两矩阵在给定边模下都严格对角占优，故是合法正定相干矩阵。既然四阶主子式的一个系数不同，推论25.2 给出联合强度分布不同。这并不要求三角形的各组边缘强度分布不同。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5 解。** 展开平方：
$$
   \mathbb E|E_i+iE_j|^2
  =d_i+d_j+iK_{ij}-i\overline{K_{ij}}
  =d_i+d_j-2\operatorname{Im}K_{ij}.
$$
在正文树边已调为正实的规范里，选择 $i=2,j=3$，第一环反向使 $\operatorname{Im}K_{23}$ 换号而不为零，因此该读数能区分二者。相对相位必须通过额外光路校准；原来五路只有 $|E_j|^2$，在求模平方前没有让两束光的复振幅重叠，不能从这些数据构造该新观测。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

令 $p_f=P(f+\sigma_0)$，则 $T=p_0 p p^*$。若 $p_0>0$ 且 $p\ne0$，唯一非零特征值为 $p_0\sum_f|p_f|^2$，特征向量可取 $p/\|p\|_2$；否则全矩阵为零。若两级都有非零输出，可见度是
$$
    \frac{2 |t_f p_f|\,|t_g p_g|}
                   {|t_f p_f|^2+|t_g p_g|^2}.
$$
这等于一当且仅当两级的输出振幅大小相等。它们的相对相位改变明条纹的位置，不改变这个条件。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

在 $[-1/2,1/2]$ 中，零级在所有方向通过；$+1$ 级只在左半通过；$-1$ 级只在右半通过。端点零测度，所以 $T(0,0)=1,\ T(1,1)=T(-1,-1)=1/2,\ T(0,1)=1/2,\ T(-1,1)=0$。对 $1+e^{2\pi ix}$，均值是 $3/2$、余弦振幅为 $1$，故像是 $3/2+\cos(2\pi ix)$，可见度 $2/3$。另一物体只含 $\pm1$ 两级，输出为均匀强度 $1$，可见度零。它的两个级都没有被完全挡住。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

两份相位因子的乘积与 $\sigma$ 无关，恰为 $e^{-2\pi i x_0\cdot(f-g)}$。于是 $T_1(f,g)=e^{-2\pi i x_0\cdot(f-g)}T(f,g)$，在 (27.3) 中等价于把 $x$ 换成 $x-x_0$，所以 $I_1(x)=I(x-x_0)$。对角值与交叉值的模都不变，任意两级的可见度也不变。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

令 $A=|t_f|\sqrt{T(f,f)}$、$B'=|t_g|\sqrt{T(g,g)}$。可见度写成
$$
    \frac{|T(f,g)|}{\sqrt{T(f,f)T(g,g)}}\,
             \frac{2AB'}{A^2+(B')^2}.
$$
第二个因子由 $(A-B')^2\ge0$ 至多为一；取 $A=B'>0$ 即达最大值。此时最大值是第一个因子，未必等于一；它等于一还需 (27.4) 的等号条件。换句话说，调平亮度能去掉振幅失衡，却不能补回缺少的共同照明。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

可取 $[-(B+F),B+F]$，因为每个移位支撑 $[-B-g,B-g]$ 都包含在内。总量为一的均匀源密度是 $1/(2(B+F))$。对频差 $\nu=f-g$，重叠长度 $(2B-|\nu|)_+$，故未归一的传递是 $(2B-|\nu|)_+/(2(B+F))$；除以零频值 $B/(B+F)$ 得 $(1-|\nu|/(2B))_+$。扩大源而保持总量不变会降低零频透过强度，却没有改变这个已经覆盖指定频带时的归一化比值。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

去掉公共倾斜相位后，零级出射振幅为 $P(\sigma)$，扰动振幅为
$$
 \delta E_\sigma(x)=\sum_f P(f+\sigma)(\widehat a(f)+i\widehat\phi(f))e^{2\pi i f\cdot x}.
$$
强度对 $\epsilon$ 的一阶项为 $2\operatorname{Re}[\overline{P(\sigma)}\,\delta E_\sigma(x)]$。加权积分给 $W(f)$ 乘原扰动系数，其共轭和给 $\overline{W(-f)}$ 乘负频系数的共轭。$a,\phi$ 为实，后一个系数为 $\widehat a(f)-i\widehat\phi(f)$，加起来就是 (28.1)。若相位常数为 $\phi_0$，扰动为 $i\phi_0P(\sigma)$，与背景的乘积纯虚，取实部为零；这是包含在 $H_\phi(0)=0$ 里的结论。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

用单位强度的中心点源，$W(f)=P(f)\overline{P(0)}=e^{i\beta f^2}\mathbf1_{[-B,B]}(f)$，它是偶函数，却未必为实。因此
$$
  H_a(f)=2\cos(\beta f^2)\mathbf1_{[-B,B]}(f),\qquad
  H_\phi(f)=-2\sin(\beta f^2)\mathbf1_{[-B,B]}(f).
$$
只要孔径内某个频率的这个相位正弦非零，弱相位就能转换为强度。偶对称只使两个方向的 $W$ 相等；式 (28.1) 中被比较的却是 $W(f)$ 和 $\overline{W(-f)}$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

对 $f=B/2$，有 $H_\phi^+(f)=-i/2$，而负频系数是共轭 $i/2$。相位余弦的正负频振幅各是 $1/2$，所以 $I_1^+(x)=\tfrac12\sin(2\pi fx)$，反照明图的一阶项恰反号。从而原强度的差为 $\epsilon\sin(2\pi fx)+O(\epsilon^2)$。若频率改为 $2B$，式 (28.4) 此处传递为零，两次照明都不能用一阶差分见到这一项。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

常量背景残留 $(1-g)I_0$；在频率 $f$，一阶系数变成
$$
              \epsilon\bigl[(1-g)H_a^+(f)\widehat a(f)
                           +(1+g)H_\phi^+(f)\widehat\phi(f)\bigr].
$$
所以不校正增益时，振幅确会漏进差分图。若读数的比例 $g$ 已知，先把第二幅除以 $g$ 再与第一幅相减，才恢复同一增益下的 (28.3)。若还有独立加性偏置，还需要分开校正；乘法校正不负责扣掉加性偏置。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

若 $H_\phi^+(f)\ne0$，用观测差除以 $2\epsilon H_\phi^+(f)$。由于两份误差独立且零均值，差的模平方期望是 $2\sigma^2$，所以相位估计误差模平方期望为
$$
             \frac{\sigma^2}{2\epsilon^2 |H_\phi^+(f)|^2}.
$$
低频 $|H_\phi^+|=|f|/B$，因而按 $|f|^{-2}$ 发散；从带内接近上截止时 $|H_\phi^+|=(2B-|f|)/B$，按 $(2B-|f|)^{-2}$ 发散。在传递为零的频点，不能用这个估计量；想让逆问题稳定，需要额外角度、先验约束或放弃这些不可辨频率。

</div>

## 第29章　有限区间上的带限相干核，究竟拥有多少接近完整的模态

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

平移区间时，$f(x)\mapsto f(x-a)$ 是 $L^2([-T,T])$ 到 $L^2([a-T,a+T])$ 的酉映射。核只依赖差值 $x-y$，故两算子由该酉映射共轭。对缩放，取 $g(x)=\sqrt b\, f(bx)$，其定义域为 $[-T/b,T/b]$ 且范数不变。$k_{bW}(x-y)=b k_W(bx-by)$，变量替换 $u=by$ 给 $(K_{bW}g)(x)=\sqrt b\,(K_W f)(bx)$（各积分用各自区间）。因此两谱相同，迹也相同。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

每个正特征值在 $(0,1)$ 内且至少有一个，故 $D=\sum\lambda_j(1-\lambda_j)>0$，而 $S-D=\sum\lambda_j^2>0$ 给 $D<S$。又 $|\sin(Ws)|\le W|s|$ 给 $|k_W|\le W/\pi$，所以
$$
 \sum\lambda_j^2=\int_{I\times I}|k_W(x-y)|^2dxdy
 \le(2T)^2 W^2/\pi^2=S^2.
$$
因此 $1-S\le D/S<1$，$TW\downarrow0$ 导致 $S\to0$，从而 $D/S\to1$。真正投影的相应亏损恒为零。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

在 $x,y\in[-T,T]$ 时，$|W(x-y)|\le 2TW=a$。所以 $k_W(x-y)/(W/\pi)=\sin(W(x-y))/(W(x-y))$ 一致趋于一（零处按连续值）。平方积分除以 $S^2=(2T)^2W^2/\pi^2$ 正是这个比值平方在 $I\times I$ 上的平均，故趋于一。$R_{\rm eff}=S^2/\operatorname{tr}K^2$ 随之趋一，这不意味着其他特征值严格为零。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

在 $\lambda_j<\alpha$ 时 $\lambda_j(1-\lambda_j)\ge(1-\alpha)\lambda_j$，所以所求上界为 $D/(1-\alpha)$。归一化后丢掉的迹占比为 $\sum_{\lambda_j<\alpha}\lambda_j/S\le D/((1-\alpha)S)$。由 $S=2TW/\pi$ 和 (29.4)，当阈值固定时该占比为 $O_\alpha(\log(2TW)/(TW))\to0$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

紧正算子最大特征值存在，且 $\sum_j\lambda_j^2\le \lambda_{\max}\sum_j\lambda_j=\lambda_{\max} S$。左侧为 $S-D$，除以 $S>0$ 即得结论。大 $TW$ 时 $D/S\to0$，而 $\lambda_{\max}<1$，夹逼给 $\lambda_{\max}\to1$，并不意味着某个有限参数下可恰好达到一。

</div>

## 第30章　为什么一张带限积分核也能由微分方程的本征模态来描述

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$L_0 f=-((1-x^2)f')'$，故 $L_0 1=0$、$L_0 x=2x$。令 $p=(3x^2-1)/2$，$p'=3x$，由 $L_0p=-3(1-3x^2)=6p$。三个本征值是 $0,2,6$，与 $n(n+1)$ 相合。非零 $n$ 次多项式 $f$ 的最高次项为 $a x^n$（$a\ne0$），乘法 $c^2x^2f$ 的最高次项 $c^2 a x^{n+2}$ 不会被保持次数的 $L_0$ 抵消；当 $c>0$ 时整体次数升两阶。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

对共同算子域乃至它们相同的二次型域，$0\le c^2\int x^2|f|^2 dx\le c^2\|f\|^2$，所以 $L_0$ 的 Rayleigh 商 $\le L_c$ 的 Rayleigh 商 $\le L_0$ 的 Rayleigh 商加 $c^2$。二者自伴且有紧预解式，应用极小极大原理（取维数 $n+1$ 子空间上的最大 Rayleigh 商再取最小）得本征值间同样的夹逼。$L_0$ 的本征值为 $n(n+1)$，得所求。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

将 (30.4) 的计算中的 $c^2x^2$ 换成 $\gamma^2x^2$，差式成为
$(x+y)(\gamma^2-c^2)(x-y) k_c(x-y)$，因为其余项仍由 sinc 方程抵消。若要求它对所有 $x,y$ 均为零，可选 $x+y\ne0$ 且 $x-y$ 小而非零，使 $k_c(x-y)\ne0$。故 $\gamma^2=c^2$，正参数假设给 $\gamma=c$。反向即引理 30.2。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

计算积分核
$$
 (F_c^*F_c)(x,y)=\int_{-1}^1\exp(ic t(y-x))dt
                  =\frac{2\sin(c(x-y))}{c(x-y)}
                  =\frac{2\pi}{c}k_c(x-y),
$$
在对角线上也按连续极限成立。另一方面
$$
 L_{c,x}\exp(icxy)
 = (c^2 y^2(1-x^2)+2icxy+c^2x^2)\exp(icxy),
$$
括号的表达式关于 $x,y$ 对称，所以两边微分作用相同。把微分移过积分，并在 $y$ 上分部积分，两次端点项均含 $1-y^2$，对多项式消失，故 $L_c F_c f=F_c L_c f$。这里复核的使用与 Hilbert 空间伴随的共轭规则相容，$F_c^*F_c$ 的计算已经单独体现了共轭。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

由第30.1题的最高项论证，任何非零多项式 $f$ 若次数为 $n$，则 $L_c f$ 次数为 $n+2$（$c>0$）。而 $\chi f$ 次数至多 $n$，不能相等。Legendre 多项式的有限线性组合可在图范数中逼近域内元素，并不意味着基向量自身已经对角化扰动后的 $L_c$；共同本征模态需要对新算子作谱分解。定理 30.4 证明共同基存在，但它的非零本征函数都不可能是多项式。

</div>

## 第31章　有限 Fourier 变换与共同微分模态，如何读出小带宽时的谱阶数

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

由复 Hilbert 空间内积，伴随核为原核交换两个变量后取复共轭，即 $e^{-icxy}$。$F_c^*F_c$ 的核是 $\int_{-1}^1 e^{ict(y-x)}dt=2\sin(c(x-y))/(c(x-y))$；反向复共轭给 $F_c F_c^*$ 相同的实偶核，故正规。乘 $c/(2\pi)$ 就是 $k_c(x-y)=\sin(c(x-y))/[\pi(x-y)]$，得到 (31.2)。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

展开 $e^{icxy}=\cos(cxy)+i\sin(cxy)$。若 $f$ 实偶函数，乘正弦成为 $y$ 的奇函数、积分零，输出是实余弦积分；若 $f$ 实奇函数，余弦部分积分为零，输出是纯虚正弦积分。若 $F_cf=\zeta f$ 且非零实 $f$，第一种迫使 $\zeta$ 实，第二种迫使 $\zeta$ 纯虚。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

$d_0=\frac12\int_{-1}^1x^2dx=1/3$；$d_1=\frac32\int_{-1}^1x^4dx=3/5$。又 $m_0=\sqrt2,m_1=\sqrt{2/3}$，所以由 (31.7)，$\lambda_0\sim (4/(2\pi))c=2c/\pi$，$\lambda_1\sim ((4/9)/(2\pi))c^3=2c^3/(9\pi)$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

$p_2=\sqrt{5/2}(3x^2-1)/2$，所以 $m_2=\tfrac12\sqrt{5/2}\,(3\cdot2/5-2/3)=\frac4{15}\sqrt{5/2}=\frac23\sqrt{2/5}$。于是 $m_2^4/(2\pi(2!)^2)=(64/2025)/(8\pi)=8/(2025\pi)$，故 $\lambda_2(c)\sim 8c^5/(2025\pi)$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

对 $|x|,|y|\le1$，把 $e^{icxy}$ 展开至 $n-1$ 阶，余项统一为 $O(c^n)$（$n=0$ 时只需用核有界）。正交条件使各低次项的 $y$ 积分均为零。故 $|F_cf(x)|\le C_n c^n\|f\|_1\le\sqrt2 C_n c^n$，再求 $x$ 的 $L^2$ 范数得所求。这个估计识别了低次矩消失时有限 Fourier 输出的特定小参数高阶衰减，而不仅是对所有输入的统一有界性。

</div>

## 第32章　带限积分谱的增长率，为什么精确地由本征函数的端点值决定

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$K_c'$ 是两个秩一实正算子的和，系数 $1/\pi>0$，故正。对实 $f$，$\langle f,K_c'f\rangle=\pi^{-1}[(\int f\cos)^2+(\int f\sin)^2]=\pi^{-1}|\int e^{icy}f(y)dy|^2$，即所求。对一般复 $f$，两个实积分的复模平方之和仍非负。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

设 $\psi=a z^m+O(z^{m+1})$、$z=x-1,a\ne0$。$-(1-x^2)\psi''=(2z+z^2)\psi''$ 的 $z^{m-1}$ 项是 $2m(m-1)a$，$2x\psi'$ 的对应项是 $2ma$，而乘法项 $(c^2x^2-\chi_n)\psi$ 至少从 $z^m$ 起。故最低阶系数 $2m^2a$ 必须为零，矛盾。解析性排除了所有 Taylor 系数都消失但函数非零的情形，所以端点非零。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

由 (32.4)，对数比值为 $\int_{c_0}^{c_1}2|\psi_n(c;1)|^2dc/c$，至多 $2M\int_{c_0}^{c_1} dc/c=2M\log(c_1/c_0)$，故 $1<\lambda_n(c_1)/\lambda_n(c_0)\le(c_1/c_0)^{2M}$。严格大于一来自端点非零。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

由正交基的 Parseval，$\sum_n |\int\psi_n\cos(cx)|^2+\sum_n |\int\psi_n\sin(cx)|^2=\int_{-1}^1(\cos^2(cx)+\sin^2(cx))dx=2$。另一方面每项两平方和为 $|(F_c\psi_n)(1)|^2=|\zeta_n|^2|\psi_n(1)|^2=(2\pi/c)\lambda_n(c)|\psi_n(1)|^2$。求和并乘 $c/(2\pi)$，得 $\sum_n\lambda_n|\psi_n(1)|^2=c/\pi$，完全没有交换迹和微分。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

记 $R(c)=\log[\lambda_n(c)/c^{2n+1}]$，由于 $\lambda_n(c)>0$ 可定义。由 (32.5)，$R'(c)=O(c)$ 在充分小的正 $c$ 上成立。因此 $\int_0^{c_0}|R'(c)|dc<\infty$，$R(c)=R(c_0)-\int_c^{c_0}R'(s)ds$ 在 $c\downarrow0$ 时趋于某个有限实值。指数化得比值趋有限严格正数；该常数的具体值需要如 (31.7) 的低次矩计算。

</div>


## 第33章　sinc 积分算子的一串非整数谱权重，怎样组成一个整数计数的概率分布

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

生成多项式是
$$
 (1/2+z/2)(2/3+z/3)(3/4+z/4).
$$
零次系数 $(1/2)(2/3)(3/4)=1/4$，三次系数 $(1/2)(1/3)(1/4)=1/24$。均值 $1/2+1/3+1/4=13/12$；方差 $1/4+2/9+3/16=95/144$。此处总成功次数至多三，生成函数因而是多项式，而无限秩 sinc 算子的生成函数通常不是有限多项式。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

被删去的计数为 $R_m=\sum_{j>m}X_j$。对任一有限尾部，独立性给均值为各 $\lambda_j$ 之和，方差为各 $v_j$ 之和，二阶矩为两者中的方差加上均值平方。因有限尾和非负递增，平方也递增，由单调收敛可取无限尾部，得到 $\mathbb E R_m^2=\sum_{j>m}v_j+(\sum_{j>m}\lambda_j)^2$。因为 $0\le v_j\le\lambda_j$ 且 $\sum\lambda_j<\infty$，两个尾部均趋零，故删尾误差在均方中消失。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

令 $q(s)=e^s/(3+e^s)$，求导累积母函数得 $q$，且 $q'=q(1-q)$。在 $s=0$ 有 $\lambda=1/4$、$v=3/16$，因此前四阶累积量为
$$
 \kappa_1=1/4,\quad\kappa_2=3/16,\quad
 \kappa_3=(3/16)(1/2)=3/32,\quad
 \kappa_4=(3/16)(1-18/16)=-3/128 .
$$
这与 (33.6) 在单个谱权重下的形式一致。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

由命题33.3，标准化三阶累积量的绝对值不超过 $D_c^{-1/2}$，四阶累积量的绝对值不超过 $D_c^{-1}$。因 $D_c=\pi^{-2}\log(2c)+O(1)$，分别是 $O((\log c)^{-1/2})$、$O((\log c)^{-1})$。前四阶矩匹配的概率法不必相同，特别是非 Gaussian 随机变量也可能有相同的前四阶矩；所以还需完整特征函数的收敛或其他极限定理，才能证明分布收敛。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

由 (33.7)，该事件的概率趋于 $\Phi(2)-\Phi(-2)=2\Phi(2)-1$，约为 $0.9545$。另一方面在任何正 $c$，由 Chebyshev 不等式，
$\Pr(|N_c-S_c|\ge2\sqrt{D_c})\le1/4$，于是所问闭区间事件的概率至少 $3/4$。后一界适用于全部 $c$，不要求大参数，但较宽松；前一值是严格的大参数极限而非保证每个有限 $c$ 都达到该概率。

</div>

## 第34章　整数谱计数不仅有中心极限，单个整数的概率和较远尾部也能被定量

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

中心化试验取值 $\pm1/2$ 且等概率，特征函数为 $\cos(s/2)$，模长 $|\cos(s/2)|=\sqrt{1-\sin^2(s/2)}\le e^{-\sin^2(s/2)/2}$。因该单因子的 $D=1/4$，右侧正是 (34.1) 的形式。在 $s=\pi$ 实际值为零，但指数界为 $e^{-1/2}>0$；这个界来自 $\sqrt{1-z}\le e^{-z/2}$ 的宽松比较，不须保留某个因子恰为零的性质。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

由 Gaussian 密度的全局最大为 $1/\sqrt{2\pi}$，(34.3) 给
$\sqrt D\,\sup_m\Pr(N_c=m)\le1/\sqrt{2\pi}+o(1)$。取最近于 $S$ 的整数 $m_c$，其标准化差趋零，由同一定理给相反的渐近下界，故 $\sup_m\Pr(N_c=m)\sim 1/\sqrt{2\pi D_c}$。使用 $D_c\sim\pi^{-2}\log(2c)$，得
$$
 \sup_m\Pr(N_c=m)\sim\frac{\sqrt{\pi/2}}{\sqrt{\log(2c)}} .
$$
这没有具体确定在哪个整数处出现最大单点概率。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

由 $\log(1+x)=x-x^2/2+x^3/3+O(x^4)$，得
$H(x)=x^2/2-x^3/6+O(x^4)$，常数和一次项都为零。若 $z=D^{2/3}$，$z/D=D^{-1/3}$，则 $D H(z/D)=\frac12D^{1/3}-1/6+O(D^{-1/3})$。上界的领先指数为 $-\tfrac12D^{1/3}$（前置因子二不改变首项）。对应 $a_c=z/\sqrt D=D^{1/6}\to\infty$ 且 $a_c/\sqrt D=D^{-1/3}\to0$，确属定理34.4 的中偏差范围。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

计算 $1-q(s)=(1-\lambda)/(1-\lambda+\lambda e^s)$，因此
$$
 \frac{q(s)(1-q(s))}{\lambda(1-\lambda)}
   =\frac{e^s}{(1-\lambda+\lambda e^s)^2}.
$$
由于 $0<\lambda<1$，分母未平方前的量是 $1,e^s$ 之间的凸组合，故比值下界是 $e^s/\max(1,e^s)^2=e^{-|s|}$，上界是 $e^s/\min(1,e^s)^2=e^{|s|}$。这些界与 $\lambda$ 无关；乘各自原方差并求和得到 (34.9)。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

有 $a_c=D_c^{1/4}\to\infty$ 且 $a_c/\sqrt{D_c}=D_c^{-1/4}\to0$。因此由 (34.8)，
$$
 \log\Pr(N_c-S_c\ge D_c^{3/4})
     =-\frac12D_c^{1/2}(1+o(1))
     =-\frac{1}{2\pi}\sqrt{\log(2c)}\,(1+o(1)).
$$
这是对数概率的领先阶；将对数中 $o(D_c^{1/2})$ 的误差指数化，可能产生不趋于一的乘法因子，故这里未得到原概率的相对误差趋零。

</div>


## 第三十五章习题解答

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$X-\lambda$ 以概率 $\lambda$ 取 $1-\lambda$，以概率 $1-\lambda$ 取 $-\lambda$，故
$$
 \mathbb E(X-\lambda)^3
 =\lambda(1-\lambda)^3-(1-\lambda)\lambda^3
 =\lambda(1-\lambda)(1-2\lambda).
$$
对有限个独立中心变量求三次期望，任何交叉项中至少有一个一次中心因子，期望为零，所以三次中心矩相加。无限族中也可由累积母函数绝对一致收敛及导数得到同一式。由于 $|1-2\lambda|\le1$，每项三阶累积量的模至多其方差，故 $|\kappa_3|\le D$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

记 $q=q_\lambda(z)$。由 $f'=q-\lambda$，有 $f''=q(1-q)$，再求导 $f'''=q(1-q)(1-2q)$。第四阶为
$$
 f^{(4)}
 =q(1-q)(1-2q)^2-2q^2(1-q)^2
 =q(1-q)(1-6q+6q^2).
$$
小复圆盘上分母 $1-\lambda+\lambda e^z$ 的模至少 $1/2$，而 $q$ 的模一致有界，并且 $q(1-q)=\lambda(1-\lambda)e^z/(1-\lambda+\lambda e^z)^2$ 带有方差因子。因此四阶导数及余项界不会在 $\lambda$ 接近端点时失控，反而随方差趋零。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

$S=n/4$、$D=3n/16$、$\kappa_3=D(1-2p)=3n/32$。所以 $a=\kappa_3/(6D^{3/2})=1/(12\sqrt D)=1/(3\sqrt{3n})$。若某个整数的标准化位置恰为 $x_m=1$，$H_3(1)=1-3=-2$，括号是 $1-2/(3\sqrt{3n})$。若没有恰好对应的整数，也可在最邻近整数处按该整数的实际 $x_m$ 代入公式，不能把两位置完全视为相同。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

令 $n=2l$，中心概率为 $2^{-2l}(2l)!/(l!)^2$。使用对数 Stirling 展开
$\log k!=(k+1/2)\log k-k+(1/2)\log(2\pi)+1/(12k)+O(k^{-3})$，
求差得到
$$
 \log \Pr(N=l)
 =-\tfrac12\log(\pi l)-\frac1{8l}+O(l^{-3}).
$$
取指数后，
$$
 \Pr(N=n/2)=\sqrt{\frac2{\pi n}}\left[1-\frac1{4n}+O(n^{-2})\right].
$$
此处 $D=n/4$、$\kappa_3=0$，所以 (35.8) 给缩放概率 $1/\sqrt{2\pi}+O(D^{-1})$；上面的精确展开验证误差确有 $n^{-1}$ 量级，而不是零。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

$\phi'=-x\phi$、$\phi''=(x^2-1)\phi$、$\phi'''=(3x-x^3)\phi$，故 $-\phi'''=(x^3-3x)\phi$。反演采用 $e^{-itx}$，对 $x$ 求三次导数会乘 $(-it)^3=-(it)^3$；所以 $(it)^3 e^{-t^2/2}$ 的反演恰为 $-\phi'''$。这说明偏斜项符号来自反演约定，不能只由多项式阶数猜测。

</div>

## 第三十六章习题解答

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

倾斜后仍为同参数 $q=pe^s/(1-p+pe^s)$ 的二项分布。匹配 $nq=m$，令 $r=m/n\in(0,1)$，解得
$$
 e^s=\frac{r(1-p)}{p(1-r)},\quad
 s=\log\frac{r(1-p)}{p(1-r)},\qquad D_s=nr(1-r).
$$
若 $r=p$，则 $s=0$；若 $r>p$，倾斜参数为正。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

此处 $G(s)=n[\log(1-p+pe^s)-sp]$、$z=n(r-p)$。所以
$I=sz-G(s)=n[rs-\log(1-p+pe^s)]$。由上一题 $1-p+pe^s=(1-p)/(1-r)$，代入整理得
$$
 I=n\left[r\log\frac rp+(1-r)\log\frac{1-r}{1-p}\right].
$$
若 $nr,n(1-r)\to\infty$，对二项概率 $\binom nm p^m(1-p)^{n-m}$ 使用 Stirling 首项，得到 $e^{-I}/\sqrt{2\pi nr(1-r)}$ 的相对等价式，与 (36.5) 的领先项一致。在该定理的有界倾斜与 $D\to\infty$ 条件下，$D_s=nr(1-r)\to\infty$，所以这里所需的两个整数也都趋无穷。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

比值为 $e^s/(1-\lambda+\lambda e^s)^2$。若 $s\ge0$，分母内的凸组合在 $[1,e^s]$，故比值在 $[e^{-s},e^s]$；若 $s\le0$，凸组合在 $[e^s,1]$，故比值在 $[e^{s},e^{-s}]$。合并得到所述界，对全部非确定项乘原方差再求和，确定项贡献两侧均为零，得
$$
 e^{-|s|}D\le D_s\le e^{|s|}D.
$$

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

当 $z$ 与 $D^{3/5}$ 同阶，$z/\sqrt D$ 与 $D^{1/10}$ 同阶趋无穷，$z/D$ 与 $D^{-2/5}$ 同阶趋零；且 $z/D^{2/3}$ 与 $D^{-1/15}$ 同阶趋零，故满足 (36.11)。若 $z/D^{2/3}\to b>0$、$\kappa_3/D\to\gamma$，则在概率指数 $-I(z)$ 中三阶修正为
$$
 \frac{\kappa_3 z^3}{6D^3}\longrightarrow \frac{\gamma b^3}6,
$$
四阶余项 $O(z^4/D^3)=O(D^{-1/3})$ 趋零。因此相比仅使用 Gaussian 指数的乘法近似，额外因子趋于 $\exp(\gamma b^3/6)$，一般不是一。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

$p=1/2$ 使每项 $\lambda(1-\lambda)(1-2\lambda)$ 为零，故 $\kappa_3=0$。由条件 $|z|\ll D^{3/4}$，四阶余项 $z^4/D^3=o(1)$，所以 $I(z)=z^2/(2D)+o(1)$。而 $|z|\gg\sqrt D$、$|z|\ll D$ 保证适用 (36.9) 对应下侧公式，得到
$$
 \Pr(N\le m)\sim\frac{\sqrt D}{|z|\sqrt{2\pi}}e^{-z^2/(2D)}.
$$
因为 $3/4>2/3$，偏度消失使得可控的充分尺度更宽。此证明没有进一步求出非零四阶项是否在临界 $D^{3/4}$ 尺度上一定产生修正。

</div>
