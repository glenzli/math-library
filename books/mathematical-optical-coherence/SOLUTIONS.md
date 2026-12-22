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
