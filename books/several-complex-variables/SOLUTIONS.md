# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 记 $R_1=R$、$R_2=S$。在闭圆盘积上，每个坐标都满足 $|z_j|\le |a_j|+R_j$。这两个上界可以同时取到：若 $a_j\ne 0$，取 $z_j=a_j+R_j a_j/|a_j|$；若 $a_j=0$，取 $z_j=R_j$。因此 $|z|^2+|w|^2$ 在闭圆盘积上的最大值恰为 $(|a_1|+R)^2+(|a_2|+S)^2$。由于球 $B$ 由严格不等式定义，闭圆盘积包含在 $B$ 中恰好要求这个最大值小于 $1$。

若该最大值等于 $1$，开圆盘积仍包含在 $B$ 中。因为对其中每个点都有 $|z_j|\le |a_j|+|z_j-a_j|<|a_j|+R_j$，平方相加严格小于 $1$。上面达到最大值的点在闭圆盘积内而不在 $B$ 内。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 共轭和乘法都是连续映射，所以 $H$ 联合连续。又有 $H(z,0)=0$ 与 $H(0,w)=0$，两条坐标轴上的限制都是零函数。

固定 $w$ 后，$z\mapsto z\overline w$ 是复线性函数，因而全纯。固定 $z_0$ 后，若 $z_0=0$，切片为零；若 $z_0\ne 0$，则它在任意 $w_0$ 处的差商是
$$
\frac{H(z_0,w_0+h)-H(z_0,w_0)}{h}
=z_0\frac{\overline h}{h}.
$$
沿实数增量和纯虚数增量分别得到 $z_0$ 和 $-z_0$，所以这个切片处处不复可微。原点的任何开邻域都含有某个 $(z_0,0)$，其中 $z_0\ne 0$。该点的第二坐标切片已不满足定义 1.1，故只检查过原点的两条轴是不够的。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 若 $RS<1$，则闭圆盘积内有 $|zw|\le RS<1$，所以它包含在 $U$ 中。若 $RS\ge 1$，取 $z=R$、$w=1/R$，则 $|w|\le S$，但 $zw=1$。因此所求条件恰为 $RS<1$。

对 $|zw|<1$，有限几何和给出
$$
Q(z,w)=(1+w)\sum_{k=0}^N(zw)^k+\frac{(1+w)(zw)^{N+1}}{1-zw}.
$$
在满足 $RS<1$ 的闭圆盘积上，余项的模不超过
$$
\frac{(1+S)(RS)^{N+1}}{1-RS}.
$$
让 $N$ 趋于无穷，并把有限和中的每一项乘开，得到
$$
Q(z,w)=\sum_{k=0}^{\infty}z^kw^k+\sum_{k=0}^{\infty}z^kw^{k+1}.
$$
两串项的绝对值上界之和不超过 $(1+S)\sum_{k=0}^{\infty}(RS)^k$。因此它们可作为一份绝对且一致收敛的幂级数来求和。$z^p w^q$ 的系数在 $q=p$ 或 $q=p+1$ 时为 $1$，其余为零。由练习 1.4 的系数取回公式，这也是定理 1.6 给出的系数。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $C_j(r_j)$ 为圆周 $|\zeta_j-a_j|=r_j$，按逆时针定向，$T_{\mathbf r}$ 为它们的乘积。设 $g_N$ 是 $g$ 的矩形部分和。由假设，$g_N$ 在 $T_{\mathbf r}$ 上一致趋于 $g$，故 $g$ 在这里连续，迭代积分按命题 1.5 证明中的参数化方法存在。用 $g_N$ 替换系数积分中的 $g$，所得误差的模至多为
$$
\sup_{\zeta\in T_{\mathbf r}}|g(\zeta)-g_N(\zeta)|
\prod_{j=1}^n r_j^{-\beta_j}.
$$
这个界来自各层圆周长和分母的模，且随 $N$ 增大趋于零。

对 $g_N$ 可逐项积分，因为它是有限和。单项式 $(\zeta-a)^\alpha$ 对应的归一化积分分解为 $n$ 个因子。第 $j$ 个因子用 $\zeta_j=a_j+r_je^{it}$ 参数化，得到
$$
\frac{1}{2\pi i}\int_{C_j(r_j)}
(\zeta_j-a_j)^{\alpha_j-\beta_j-1}\,\mathrm d\zeta_j
=\frac{r_j^{\alpha_j-\beta_j}}{2\pi}
\int_0^{2\pi}e^{i(\alpha_j-\beta_j)t}\,\mathrm dt.
$$
若 $\alpha_j=\beta_j$，该因子为 $1$；否则指数中的频率是非零整数，积分为零。因此乘积只在 $\alpha=\beta$ 时为 $1$，其余都为零。一旦 $N\ge\max_j\beta_j$，对 $g_N$ 的系数积分就等于 $b_\beta$。取极限便得到对 $g$ 的结论。

对于定理 1.6 的两组积分半径，取一组比两者都小的正半径。两个展开都在这个较小闭圆盘积上一致收敛到同一个 $f$。在同一组小圆周上使用刚证明的取系数公式，两套系数都等于同一个积分值，因而相同。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 以原点为中心，给每个坐标选同一个半径 $R>0$。相应的闭圆盘积包含在 $\mathbb C^n$ 中，故定理 1.6 适用。由练习 1.4，所得系数 $c_\alpha$ 与 $R$ 无关。在圆周积上 $\max_j|\zeta_j|=R$，所以式 (1.3) 给出
$$
|c_\alpha|\le C\,\frac{(1+R)^m}{R^{|\alpha|}}
\qquad (R>0).
$$
当 $|\alpha|>m$ 时，右端在 $R\to\infty$ 时趋于零，故 $c_\alpha=0$。

对于任意 $z\in\mathbb C^n$，取 $R>\max_j|z_j|$，再由定理 1.6 在该圆盘积上的展开可知
$$
f(z)=\sum_{|\alpha|\le m}c_\alpha z^\alpha.
$$
满足 $|\alpha|\le m$ 的多重指数只有有限个，所以这是整个 $\mathbb C^n$ 上的多项式；当 $m=0$ 时，它是常数。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 展开两个分量，得
$$
F(a+h)-F(a)=
\begin{pmatrix}
2a_1a_2h_1+a_1^2h_2\\
-h_1+2a_2h_2
\end{pmatrix}
+
\begin{pmatrix}
a_2h_1^2+2a_1h_1h_2+h_1^2h_2\\
h_2^2
\end{pmatrix}.
$$
当 $\|h\|\le1$ 时，$|h_1^2h_2|\le\|h\|^3\le\|h\|^2$；其余二次单项式的绝对值各不超过相应系数的绝对值乘以 $\|h\|^2$。因此可取
$$
C_a=1+|a_2|+2|a_1|.
$$
第一列向量式给出复线性近似，第二列向量式除以 $\|h\|$ 后趋于零。由定义 2.2，导数矩阵为
$$
DF(a)=\begin{pmatrix}
2a_1a_2 & a_1^2\\
-1 & 2a_2
\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 对任意 $a=(a_1,a_2)$，
$$
Q(a+h)-Q(a)=\overline{a_2}h_1+a_1\overline{h_2}
+h_1\overline{h_2}.
$$
前两项构成实线性映射 $S$，末项的绝对值不超过 $\|h\|^2$。由定义 2.2，$Q$ 处处实可微，且 $D_{\mathbb R}Q(a)=S$。

若 $Q$ 在 $a$ 复可微，由命题 2.4，必须有 $S(ie_2)=iS(e_2)$。两边分别为 $-ia_1$ 和 $ia_1$，故 $a_1=0$。反之，若 $a_1=0$，$S(h)=\overline{a_2}h_1$ 本身就是复线性的，同一个余项估计给出复微分
$$
DQ(0,a_2)h=\overline{a_2}h_1.
$$
复可微点集 $\{(0,a_2):a_2\in\mathbb C\}$ 不含任何非空开集，因为任意小地改动第一坐标就能离开它。若 $Q$ 在某个非空开集全纯，命题 2.3 会使其中每一点都复可微，所以这是不可能的。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 记 $T(z_1,z_2)=(z_1+z_2,z_1z_2)$，则 $H=f\circ T$，且 $T(a)=w$。$T$ 在 $a$ 的一次增量是 $(h_1+h_2,\ a_2h_1+a_1h_2)$，第二分量剩下的项是 $h_1h_2$。由命题 2.3，
$$
DT(a)=\begin{pmatrix}1&1\\a_2&a_1\end{pmatrix}.
$$
同一命题保证 $f$ 在 $w$ 复可微。记 $A=f_{w_1}(w)$、$B=f_{w_2}(w)$，由命题 2.6，
$$
DH(a)=\begin{pmatrix}A&B\end{pmatrix}DT(a)
=\begin{pmatrix}A+a_2B&A+a_1B\end{pmatrix}.
$$
若 $a_1\ne a_2$，两列同为零时，相减得 $(a_1-a_2)B=0$，故 $B=0$，进而 $A=0$。反之 $A=B=0$ 足以使 $DH(a)=0$。若 $a_1=a_2=\lambda$，两列相同，充要条件是
$$
f_{w_1}(2\lambda,\lambda^2)+\lambda f_{w_2}(2\lambda,\lambda^2)=0.
$$
这个条件不要求两个偏导各自为零，例如取 $f(w_1,w_2)=w_2-\lambda w_1$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 写 $f=u+iv$。在 $W$ 上，$v\equiv0$。因 $W$ 是开集，在每个 $b\in W$ 处，沿任一实坐标方向作充分小的增量都还在 $W$ 内，所以 $v_{x_j}(b)=v_{y_j}(b)=0$。命题 2.3 给出 $f$ 在 $b$ 的复微分。应用命题 2.4，得到 $u_{x_j}(b)=u_{y_j}(b)=0$，从而 $Df(b)=0$。

取 $a\in W$ 和 $P(a,r)\subset W$。对任意 $z\in P(a,r)$，整条线段 $a+t(z-a)$（$0\le t\le1$）都在该圆盘积内。实值函数
$$
\phi(t)=f(a+t(z-a))
$$
在 $[0,1]$ 上连续，并在 $(0,1)$ 上可导：把沿线段的增量代入定义 2.2 的近似即可得到连续性和导数 $\phi'(t)=Df(a+t(z-a))(z-a)=0$。由实变量中值定理，$\phi(1)=\phi(0)$。所以 $f$ 在 $P(a,r)$ 上等于常数 $f(a)$。常数函数也全纯，故由定理 2.9，$f$ 在整个 $U$ 上等于 $f(a)$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 因 $U$ 开且含原点，取 $P(0,r)\subset U$。两列数从某项开始都在圆盘 $D_r=\{t\in\mathbb C:|t|<r\}$ 内。先固定一个满足 $v_k\in D_r$ 的 $k$，考虑 $z_1\mapsto f(z_1,v_k)$。在任一点 $(b,v_k)$ 的局部展开中把第二个增量取为零，就得到这个单变量函数在 $b$ 的局部幂级数；保留下来的项仍满足定义 2.1 的可和条件。它在充分靠后的每个 $u_j$ 处为零，零点在 $D_r$ 中聚于 $0$。圆盘连通，由引理 2.8，
$$
f(z_1,v_k)=0\qquad(z_1\in D_r).
$$

再固定任意 $z_1\in D_r$。函数 $z_2\mapsto f(z_1,z_2)$ 同样在 $D_r$ 上各点有局部幂级数，这次把第一个增量取为零即可。它在充分靠后的每个 $v_k$ 处为零，故由引理 2.8，它在 $D_r$ 上恒为零。这样就证明了 $f$ 在整个 $P(0,r)$ 上为零。最后对 $f$ 和零函数应用定理 2.9，得 $f\equiv0$ 于 $U$。

若只要求同下标的点为零，结论不成立。取 $U=\mathbb C^2$，$u_j=1/j$，$v_j=1/j^2$。例 2.10 的函数 $f(z_1,z_2)=z_2-z_1^2$ 在每个 $(u_j,v_j)$ 处都为零，却有 $f(0,1)=1$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 取 $0<\rho<2$、$1<\sigma<3$，在式 (3.1) 中令 $z=\rho e^{it}$、$w=\sigma e^{is}$。由于 $dz=iz\,dt$、$dw=iw\,ds$，得到
$$
c_{p,q}(f)=\frac{\rho^{-p}\sigma^{-q}}{(2\pi)^2}
\int_0^{2\pi}\int_0^{2\pi}
f(\rho e^{it},\sigma e^{is})e^{-i(pt+qs)}\,ds\,dt.
$$
若被积函数中的 $f$ 是单项式 $z^aw^b$，两个角变量的指数分别为 $(a-p)t$ 和 $(b-q)s$。非零整数频率在一整圈上的积分为零；若 $a=p$ 且 $b=q$，两个积分都给出 $2\pi$，半径因子也恰好抵消。逐项计算便得
$$
c_{0,0}(f)=2,\qquad c_{2,-1}(f)=1,\qquad c_{-2,1}(f)=-3,
$$
其余系数全部为零。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 在 $P_-$ 上有 $|zw|<1$，因而
$$
\frac1{1-zw}=\sum_{k=0}^\infty z^kw^k.
$$
对 $K(a,b)\subset P_-$，有 $b_1b_2<1$，故该级数在 $K(a,b)$ 上一致绝对收敛。由定理 3.3 的唯一性，$c_{p,q}=1$ 当 $p=q\ge0$，其余为零。

在 $P_+$ 上有 $|zw|>1$，这时应先提出 $-(zw)^{-1}$：
$$
\frac1{1-zw}=-\frac{(zw)^{-1}}{1-(zw)^{-1}}
=-\sum_{k=1}^\infty z^{-k}w^{-k}.
$$
在 $K(a,b)\subset P_+$ 上，几何级数的比值的模至多为 $(a_1a_2)^{-1}<1$。同样由定理 3.3，$c_{p,q}=-1$ 当 $p=q\le-1$，其余为零。

命题 3.2 要求换半径的全程都处在同一个全纯的圆环直积内。一个圆环直积若同时包含 $P_-$ 和 $P_+$，两个半径区间都必须包含 $1$，从而包含 $(1,1)$。若一个全纯函数 $F$ 在这个连通的直积上延拓了分式，由第二章定理 2.9，$(1-zw)F=1$ 会在整个直积上成立；在 $(1,1)$ 处矛盾。因此不能用命题 3.2 把这两组半径连起来。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 由半径的严格不等式，$0<\lambda<1$。定理 3.3 的式 (3.3) 给出
$$
\sup_K |c_\alpha(f)z^\alpha|\le M\lambda^{\sum_{j=1}^n|\alpha_j|}.
$$
由定理 3.3，误差可按余项逐项估计。每个被截去的 $\alpha$ 至少有一个坐标满足 $|\alpha_j|>N$。把这些坐标分别计数，即使有重复也仍给出上界：
$$
\begin{aligned}
\sup_K|f-S_N|
&\le M\sum_{j=1}^n
\left(\sum_{|k|>N}\lambda^{|k|}\right)
\left(\sum_{k\in\mathbb Z}\lambda^{|k|}\right)^{n-1}\\
&=nM\frac{2\lambda^{N+1}}{1-\lambda}
\left(\frac{1+\lambda}{1-\lambda}\right)^{n-1}.
\end{aligned}
$$
第一种和只数绝对值大于 $N$ 的正负整数，第二种和还含零次项 $1$，所以两个几何级数的分子不同。$n=1$ 时，其余坐标的乘积取 $1$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 固定第二个半径为题给的 $\sigma$，让第一个半径取任意 $0<\rho<\delta$。由命题 3.2 的式 (3.2) 和题设上界，
$$
|c_{p,q}(f)|\le C\rho^{-m-p}\sigma^{-q}.
$$
左侧与 $\rho$ 无关。如果 $p<-m$，则 $-m-p>0$，令 $\rho\downarrow0$，得到 $c_{p,q}(f)=0$。这里只需要在第二个坐标的一个圆周上控制函数，因为改变第一个半径不会改变系数。

令 $g(z,w)=z^mf(z,w)$。直接代入式 (3.1) 得到 $c_{p,q}(g)=c_{p-m,q}(f)$。当 $p<0$ 时，$p-m<-m$，所以 $g$ 的第一个坐标没有负幂。由命题 3.4，$g$ 全纯延拓到所要求的直积。临界指数 $p=-m$ 不一定消失：取 $f(z,w)=z^{-m}$，它满足题设，而 $c_{-m,0}(f)=1$。当 $m=0$ 时，这个反例就是常数函数 $1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 取 $0<\rho<\varepsilon$。对每个整数 $p<0$，定义
$$
g_p(w)=\frac1{2\pi i}\int_{|\zeta|=\rho}
f(\zeta,w)\zeta^{-p-1}\,d\zeta,\qquad w\in A(1,3).
$$
当 $w\in B$ 时，可以把积分中的 $f$ 换成 $G$。因为 $-p-1\ge0$，新的被积函数关于 $\zeta$ 在闭圆盘 $|\zeta|\le\rho$ 的开邻域内全纯，所以 $g_p(w)=0$。

接下来说明 $g_p$ 在整个 $A(1,3)$ 上全纯。任取 $w_*\in A(1,3)$，选 $s>0$，使闭圆盘 $|\xi-w_*|\le s$ 包含于这个圆环。固定 $|\zeta|=\rho$，对 $f(\zeta,\,\cdot\,)$ 用圆盘 Cauchy 公式。再对 $\zeta$ 积分，交换两个连续被积函数的圆周积分，得到
$$
g_p(w)=\frac1{2\pi i}\int_{|\xi-w_*|=s}\frac{g_p(\xi)}{\xi-w}\,d\xi,
\qquad |w-w_*|<s .
$$
将积分核按 $(w-w_*)/(\xi-w_*)$ 展开，在较小闭圆盘上一致绝对收敛，逐项积分就给出 $g_p$ 的局部幂级数，故它在 $w_*$ 附近全纯。

现在用第二章定理 2.9在一元情形的版本：连通开集上全纯的两个函数，若在非空开子集上一致，则在整个开集上一致。圆环 $A(1,3)$ 连通，$g_p$ 在其中的非空开圆盘 $B$ 上为零，故在整个圆环上为零。于是对任意整数 $q$，在式 (3.1) 中先积第一个变量，得到 $c_{p,q}(f)=0$。命题 3.4 给出整个直积上的延拓。

若只知道一条切片可以延拓，结论不成立。取 $f(z,w)=(w-w_0)/z$，则 $f(\,\cdot\,,w_0)$ 恒为零，当然可以延拓。但按定理 3.3 的唯一性，这个有限 Laurent 和有 $c_{-1,1}(f)=1$，所以由命题 3.4，不能把第一个因子换成整张圆盘。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。**　$f$ 是多项式，可以取任意有限的 $R>r$ 应用命题 4.3。将 $f$ 代入取系数积分，
$$
c_\alpha=\frac{1}{r^\gamma}\prod_{j=1}^n
\left(\frac{1}{2\pi i}\int_{|\zeta_j-a_j|=r_j}
(\zeta_j-a_j)^{\gamma_j-\alpha_j-1}\,d\zeta_j\right)
=
\begin{cases}
1/r^\gamma,&\alpha=\gamma,\\
0,&\alpha\ne\gamma.
\end{cases}
$$
这里每个圆周因子都按命题 4.5 证明中的公式计算。在 $T(a;r)$ 上，每个 $|(\zeta_j-a_j)/r_j|$ 都等于 $1$，故 $M_r=1$。因此 $|c_\gamma|=M_r/r^\gamma$，包括 $\gamma=0$ 的情形，常数不能改小。

不能用坐标轴上的最大模替代 $M_r$。在 $n\ge2$ 时，取 $\gamma=(1,1,0,\ldots,0)$。每条过 $a$ 的坐标轴上至多有一个坐标偏离 $a$，故 $f$ 在这些轴上恒为零，但 $c_\gamma=1/(r_1r_2)>0$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。**　由定理 4.4，误差是在指标长方体以外的 Taylor 项之和。命题 4.3 将每一项在 $K(a;s)$ 上的模控制在 $M_r\prod_j q_j^{\alpha_j}$ 以内。所有指标的几何权重之和为 $\prod_j(1-q_j)^{-1}$，长方体以内的权重之和为
$$
\prod_{j=1}^n\sum_{k=0}^{N_j}q_j^k
=\prod_{j=1}^n\frac{1-q_j^{N_j+1}}{1-q_j}.
$$
两者相减，乘上 $M_r$，就是所求的误差上界。若某个 $q_j=0$，该坐标只在指数为零时贡献权重，公式仍成立。

当 $n=2$ 且 $q_1=q_2=1/2$ 时，上界是 $4M_r[1-(1-2^{-(N+1)})^2]$。用 $1-(1-x)^2=2x-x^2\le 2x$，它不超过 $8M_r\,2^{-(N+1)}$。取 $N=9$，上界不超过 $M_r/128$，因此满足要求。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。**　使用一元最大模原理的闭圆盘版本：若函数在闭圆盘的一个开邻域上全纯，则它在闭圆盘上的最大模等于圆周上的最大模。任取 $w\in K(a;r)$，固定其余坐标，在第一个坐标圆周上选一点，使 $|f|$ 不小于 $|f(w)|$。保持这个新坐标不变，再对第二个坐标做同样的选择。每一步的切片都在半径 $R_j$ 的开圆盘上全纯，包含所用的闭圆盘。这样得到一个 $T(a;r)$ 上的点，其函数模不小于 $|f(w)|$。反过来 $T(a;r)\subset K(a;r)$，故两处最大模相等。

现在固定 $z\in K(a;s)$，令 $\rho=r-s$。若 $\xi\in K(z;\rho)$，则
$$
|\xi_j-a_j|\le|\xi_j-z_j|+|z_j-a_j|\le \rho_j+s_j=r_j,
$$
所以 $K(z;\rho)\subset K(a;r)$。而 $P(z;R-s)\subset P(a;R)$，因为同一三角不等式在开圆盘内给出严格上界 $R_j$。因此可以在中心 $z$、积分半径 $\rho<R-s$ 应用命题 4.3。积分圆周积 $T(z;\rho)$ 上的最大模不超过 $M_r$，故 $|\partial^\alpha f(z)|\le\alpha!M_r/\rho^\alpha$。对所有这样的 $z$ 取上确界，得到结论。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。**　令 $c_\alpha$ 为中心 $0$ 处的 Taylor 系数。由于 $f$ 在整个 $\mathbb C^n$ 上全纯，任意正半径向量 $r$ 都可以作为命题 4.3 的积分半径。在 $T(0;r)$ 上应用增长条件，得到
$$
|c_\alpha|\le C\prod_{j=1}^n\frac{(1+r_j)^{m_j}}{r_j^{\alpha_j}}.
$$
若某个 $\alpha_k>m_k$，固定其余半径为 $1$，只令 $r_k\to\infty$。右端趋于零，因为 $(1+r_k)^{m_k}/r_k^{\alpha_k}$ 趋于零。左端与 $r_k$ 无关，所以 $c_\alpha=0$。这一步需要分别改变半径，才能分别限制各个坐标上的次数。

于是只有满足 $\alpha_j\le m_j$ 对所有 $j$ 都成立的有限多个系数可能非零。定理 4.4 可在任意大的有限多圆盘上应用，因此 $f$ 在整个 $\mathbb C^n$ 上等于这个有限和。反过来，对这样的多项式，每个单项式都满足 $|z^\alpha|\le\prod_j(1+|z_j|)^{m_j}$。取 $C$ 为所有系数绝对值之和再加 $1$，由三角不等式得到所需估计。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。**　写 $c_{p,q}$ 为 $f$ 在原点的 Taylor 系数。对固定的 $\theta$，把旋转后的坐标代入定理 4.4 的展开，所得系数为 $e^{i(p-2q)\theta}c_{p,q}$。旋转不改变坐标的模，故这一展开仍在每个内部圆周积上一致收敛。它表示同一个 $f$，因此命题 4.5 给出
$$
e^{i(p-2q)\theta}c_{p,q}=c_{p,q}
\qquad\text{对所有 }\theta\in\mathbb R.
$$
若 $p\ne2q$，取 $\theta=\pi/(p-2q)$，便有 $c_{p,q}=0$。剩下的项都是 $(z_1^2z_2)^q$ 的倍数。

令 $g(w)=\sum_{q\ge0}c_{2q,q}w^q$。给定 $0\le\rho<1$，选 $\rho^{1/3}<t<1$。由命题 4.3，在 $|w|\le\rho$ 上，
$$
|c_{2q,q}w^q|\le M_{(t,t)}(\rho/t^3)^q.
$$
这给出单位圆盘内每个紧子圆盘上的绝对一致收敛。由一元幂级数的基本定理，在开圆盘内绝对收敛的幂级数在那里表示全纯函数，故 $g$ 在单位圆盘内全纯。代回 $w=z_1^2z_2$，由定理 4.4 得到 $f(z)=g(z_1^2z_2)$。

最后，每个 $|w|<1$ 都能写成这样的乘积：选实数 $u$ 满足 $\sqrt{|w|}<u<1$，取 $z_1=u,\ z_2=w/u^2$。这两个坐标都在单位圆盘内，所以所求的 $g(w)$ 必须等于 $f(u,w/u^2)$，从而 $g$ 唯一。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解**

固定 $z\in\Delta$。函数 $h_z(\zeta)=1/(2-z-\zeta)$ 在 $\Delta$ 上全纯，因为 $|z+\zeta|\le |z|+|\zeta|<2$。因此它在闭圆盘 $|\zeta|\le\rho$ 的一个开邻域上全纯。若 $|w|<\rho$，一变量 Cauchy 公式给出
$$
\frac{1}{2\pi i}\int_{C_\rho}\frac{h_z(\zeta)}{\zeta-w}\,d\zeta
=h_z(w)=\frac{1}{2-z-w}.
$$
若 $|w|>\rho$，则 $\zeta=w$ 在闭圆盘之外。整个被积函数在包含闭圆盘的开圆盘 $\{|\zeta|<|w|\}$ 上全纯，由一变量 Cauchy 定理，积分为 $0$。

定理 5.3 只在 $|w|<\rho$ 时用半径 $\rho$ 的积分计算延拓。对 $|w|>\rho$ 的点，应另选一个大于 $|w|$ 的半径，此时 $w$ 才在积分圆周内。若 $|w|=\rho$，被积函数在积分路径上的 $\zeta=w$ 处有极点，因为 $h_z(w)\ne0$，所以式 (5.1) 不定义普通的圆周积分。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解**

对 $|w|<\rho$，展开
$$
\frac{1}{\zeta-w}=\sum_{n=0}^{\infty}\frac{w^n}{\zeta^{n+1}},
\qquad \zeta\in C_\rho.
$$
这是在圆周上一致收敛的几何级数。对 $j=1,2$，再乘上 $\zeta^{-j}$ 并逐项积分，出现的都是 $\zeta^{-j-n-1}$。每一项在去心平面上都有原函数 $\zeta^{-j-n}/(-j-n)$，所以沿 $C_\rho$ 的积分为零。另一方面，固定 $z\in\Delta$，函数 $\zeta\mapsto q(z)/(1-z\zeta)$ 在 $\Delta$ 上全纯。由一变量 Cauchy 公式，
$$
(T_\rho g)(z,w)=\frac{q(z)}{1-zw}
\qquad ((z,w)\in P_\rho).
$$

如果存在题设的全纯函数 $f$，定理 5.3 给出它在 $P$ 上的延拓，并说明延拓在 $P_\rho$ 上等于刚算出的积分。因此，对每个 $z\in\Delta$ 和每个 $b<|w|<\rho$，有
$$
\frac{\alpha(z)}{w^2}+\frac{\beta(z)}{w}=0.
$$
乘以 $w^2$ 后，在这个圆环中取两个不同的 $w$，两式相减即得 $\beta(z)=0$，再代回得 $\alpha(z)=0$。反过来，若 $\alpha=\beta=0$ 于 $\Delta$，则 $q(z)/(1-zw)$ 本身就在 $P$ 上全纯，限制到 $H_{a,b}$ 即可。故充要条件是 $\alpha,\beta$ 都恒为零，$q$ 无须满足额外条件。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解**

对固定的 $k\ge1$，在 $\Delta\times C_{\rho_0}$ 上令 $g_k(z,\zeta)=\zeta^k g(z,\zeta)$。它连续，且固定 $\zeta$ 后关于 $z$ 在 $\Delta$ 上全纯。命题 5.2 说明 $T_{\rho_0}g_k$ 在 $\Delta\times\Delta_{\rho_0}$ 上全纯。取 $w=0$，所得切片就是 $L_k$，所以 $L_k$ 在 $\Delta$ 上全纯。

若 $g$ 有全纯延拓 $G$，则对每个固定的 $z\in\Delta$，$\zeta^{k-1}G(z,\zeta)$ 在整个 $\Delta$ 上全纯，而在 $C_{\rho_0}$ 上等于 $\zeta^{k-1}g(z,\zeta)$。一变量 Cauchy 定理给出 $L_k(z)=0$，特别是在 $E$ 上为零。

反过来，设所有 $L_k$ 都在 $E$ 上为零。因为 $\Delta$ 连通，而 $E$ 在其中有聚点，一变量恒等原理给出 $L_k\equiv0$。对固定的 $z\in\Delta$，函数 $g(z,\cdot)$ 在整个圆环 $A_b$ 上全纯。用一变量 Laurent 展开定理：这样的函数在圆环上等于其 Laurent 级数，且第 $n$ 个系数为
$$
a_n(z)=\frac{1}{2\pi i}\int_{C_\sigma}
\frac{g(z,\zeta)}{\zeta^{n+1}}\,d\zeta,
\qquad n\in\mathbb Z,
$$
其中可取任意 $b<\sigma<1$。取 $\sigma=\rho_0$ 可见 $a_{-k}=L_k$，故负次系数全部消失。

对任意 $b<\sigma<1$，把 $g$ 的圆周限制代入命题 5.2，得到在 $P_\sigma$ 上全纯的 $G_\sigma$。在 $|w|<\sigma$ 时展开 $1/(\zeta-w)$，由圆周上的一致收敛可以逐项积分，得到
$$
G_\sigma(z,w)=\sum_{n=0}^{\infty}a_n(z)w^n.
$$
系数与 $\sigma$ 无关，所以不同的 $G_\sigma$ 在公共的圆盘积上一致。对每个 $(z,w)\in P$ 取 $\sigma>\max\{b,|w|\}$，以 $G_\sigma(z,w)$ 定义 $G(z,w)$；它局部等于某个全纯的 $G_\sigma$，因而在 $P$ 上全纯。若 $(z,w)\in U$，上式就是去掉零的负次项后的 Laurent 展开，故 $G(z,w)=g(z,w)$。这就给出了所求延拓。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解**

圆周积 $\{|z|=c,\ |w|=\rho\}$ 是 $U$ 内的紧集，所以 $M$ 存在，且在这个集合上 $F=f$。固定 $|z|\le c$，函数 $F(z,\cdot)$ 在包含闭圆盘 $|w|\le\rho$ 的开集 $\Delta$ 上全纯。由一变量最大模原理，
$$
|F(z,w)|\le\max_{|\zeta|=\rho}|F(z,\zeta)|
\qquad (|w|\le\rho).
$$
对每个 $|\zeta|=\rho$，函数 $F(\cdot,\zeta)$ 同样在包含闭圆盘 $|z|\le c$ 的开集 $\Delta$ 上全纯。再用一次最大模原理，将 $|F(z,\zeta)|$ 从上方估计为 $\max_{|\xi|=c}|F(\xi,\zeta)|\le M$。这就得到所求的界。

第四章命题 4.3 的系数公式适用于在闭圆盘积的一个开邻域上全纯的函数：圆心处的 Taylor 系数由两条边圆周上的迭代 Cauchy 积分给出。这里整个闭圆盘积包含在 $P$ 内，因而对 $m,n\ge0$，
$$
A_{mn}=\frac{1}{(2\pi i)^2}
\int_{|\xi|=c}\int_{|\zeta|=\rho}
\frac{f(\xi,\zeta)}{\xi^{m+1}\zeta^{n+1}}
\,d\zeta\,d\xi.
$$
两条圆周均取逆时针方向；积分中用 $f$ 代替 $F$，因为圆周积位于 $U$。用圆周长度估计积分的模，得到
$$
|A_{mn}|\le
\frac{(2\pi c)(2\pi\rho)}{(2\pi)^2}\,
\frac{M}{c^{m+1}\rho^{n+1}}
=\frac{M}{c^m\rho^n}.
$$

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解**

充要条件是 $z_*w_*\ne1$。在 $P$ 中总有 $|zw|<1$，所以 $1/(1-zw)$ 在 $P$ 上全纯。它在 $H_{a,b}$ 上等于 $f$，故由定理 5.3 的唯一性，它就是 $F$。

若 $z_*w_*\ne1$，由分母的连续性，可取 $p$ 的开邻域 $N$，使 $1-zw$ 在 $N$ 中处处不为零。在 $N$ 上用同一个式子定义 $G$ 即可。

若 $z_*w_*=1$，因为 $p\in\partial P$，有 $|z_*|\le1$、$|w_*|\le1$。对 $0<t<1$，点 $(tz_*,tw_*)$ 在 $P$ 内，并在 $t\uparrow1$ 时趋于 $p$。假如所求的 $N,G$ 存在，这些点最终都在 $N\cap P$ 中，因而
$$
G(tz_*,tw_*)=F(tz_*,tw_*)=\frac{1}{1-t^2}.
$$
右边趋于无穷，与 $G$ 在 $p$ 处连续矛盾。因此这样的邻域延拓不存在。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 总有 $K\subseteq\widehat K_D$。若 $p\in D\setminus K$，对每个 $q\in K$，选一个坐标 $j(q)$ 使 $p_{j(q)}\ne q_{j(q)}$。定义多项式
$$
P(z)=\prod_{q\in K}\bigl(z_{j(q)}-q_{j(q)}\bigr).
$$
它在每个 $q\in K$ 处至少有一个因子为零，但在 $p$ 处没有零因子。所以 $|P(p)|>\max_K|P|=0$，排除 $p$。因此有限集的全纯凸包就是它自己。例如取单位圆盘内的 $K=\{-1/2,1/2\}$，其实凸包是整个线段 $[-1/2,1/2]$，而全纯凸包仅有两个端点。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 设 $f\in\mathcal O(D)$。对 $|w|\le s$，先固定 $w$，在 $|z|\le r$ 用最大模原理，得
$$
|f(z,w)|\le\max_{|\zeta|=r}|f(\zeta,w)|.
$$
对每个 $|\zeta|=r$ 再固定 $\zeta$，在 $|w|\le s$ 用最大模原理，得 $|f(\zeta,w)|\le\max_{|\eta|=s}|f(\zeta,\eta)|$。两者接起来给 $|f(z,w)|\le\max_K|f|$，于是闭圆盘积含在凸包中。反之，坐标函数 $z$、$w$ 都全纯，且在 $K$ 上模的最大值分别为 $r,s$。超出任一闭圆盘的点会被相应坐标函数排除。因此 $\widehat K_D=\{|z|\le r,\ |w|\le s\}$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 取 $L(z,w)=\bar a z+2\bar b w$。边界点满足 $|a|^2+2|b|^2=1$，因而加权 Cauchy–Schwarz 给
$$
|L(z,w)|
\le\sqrt{|a|^2+2|b|^2}\sqrt{|z|^2+2|w|^2}
<1\qquad ((z,w)\in D).
$$
所以 $1-L$ 在 $D$ 上不为零，$f=1/(1-L)$ 在 $D$ 上全纯。沿 $(z,w)=(ta,tb)$，$0<t<1$，有 $L(ta,tb)=t$，故 $f(ta,tb)=1/(1-t)\to+\infty$。该径向路径在 $D$ 内趋于 $p$，于是不存在在 $p$ 附近全纯、且与该函数在域内交叠处一致的延拓。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 对 $f\in\mathcal O(D)$，固定任一 $|z|=a$，函数 $f(z,\cdot)$ 在 $\Delta$ 内全纯。最大模原理给 $|f(z,w)|\le\max_{|\eta|=b}|f(z,\eta)|$ 对 $|w|\le b$ 成立，所以集合 $\{|z|=a,\ |w|\le b\}$ 包含在凸包中。反向分别测试 $z,1/z,w$。这些函数在 $K$ 上的最大模依次是 $a,1/a,b$；它们强制
$$
|z|\le a,\qquad |z|^{-1}\le a^{-1},\qquad |w|\le b .
$$
前两个条件合为 $|z|=a$，得到等号。正是 $1/z$ 挡住了向较小模长的扩张；它在本题的带孔域上全纯，却不是双圆盘上的全纯函数。这就是全纯凸包依赖于环境域的具体方式。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 映射 $\gamma(\zeta)=(r\zeta,r^2\zeta^2)$ 将单位圆的边界送到 $K$，其闭圆盘像位于 $\Delta^2$，所以命题 6.2 说明 $\{(z,z^2):|z|\le r\}$ 含在凸包内。最大模原理这里只管 $\gamma$ 的像，不排除别的点也同时满足所有测试。对此用多项式 $P(z,w)=w-z^2$：它在 $K$ 上恒零，故凸包必须装在 $P=0$ 的集合中。再用坐标函数 $z$ 的最大模限制为 $r$，便得反向包含。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 令 $A=1+\|z\|^2$。从例 7.3 取 $f_j(z)=z_j$、$\epsilon=1$，得到
$$
\mathcal L_u(z;v)=\frac{A\|v\|^2-|\sum_j\overline z_jv_j|^2}{A^2}.
$$
由 Cauchy–Schwarz，分子至少为 $(A-\|z\|^2)\|v\|^2=\|v\|^2$，故对非零 $v$ 严格为正。对 $z\ne0$，单位平行方向 $v=z/\|z\|$ 的内积模平方为 $\|z\|^2$，所以读数是 $1/A^2$；若单位 $v$ 与 $z$ Hermitian 正交，则该项为零，读数为 $1/A$。在 $z=0$ 处全部单位方向的读数都是 $1$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 取 $\rho=|z|^2+|w|^4-1$，有
$$
\partial\rho(v)=\bar z\,v_z+2|w|^2\bar w\,v_w,\qquad
\mathcal L_\rho(v)=|v_z|^2+4|w|^2|v_w|^2.
$$
$\partial\rho$ 同时在两个分量为零，只可能在 $(0,0)$，它不是边界点。因此边界光滑，且 Levi 形式在整个复空间已半正定，所以在复切空间也半正定。若 $w\ne0$，整个型正定，当然强拟凸。若 $w=0$，边界点满足 $|z|=1$；此时复切条件是 $v_z=0$，在这整个复切直线上 Levi 形式为零，故正好这些点不强拟凸。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 在边界点使用平移与实正交坐标，把边界局部写成 $x_{2n}=g(x')$，使域在上方。由实凸性，$g$ 在足够小的底部凸邻域上凸：对两个底点，先分别取图像上方很小距离的两点；它们的线段在域内，且可以选邻域使线段保持在同一图柱内。将这两个距离趋于零，得到插值时图像高度不超过两端高度的线性插值。

于是 $\rho(x',x_{2n})=g(x')-x_{2n}$ 是局部定义函数，作为实函数，其 Hessian 半正定。原复坐标与这些实坐标只相差一个实仿射等距变换，所以回到原坐标后实 Hessian 仍半正定。对一个复方向 $v$，令 $v_{\mathbb R}$ 是对应实方向，$Jv_{\mathbb R}$ 是乘 $i$ 的方向，直接沿 $p+(t+is)v$ 求 Laplace 算子，得到
$$
4\mathcal L_\rho(p;v)
=D^2\rho(p)[v_{\mathbb R},v_{\mathbb R}]
+D^2\rho(p)[Jv_{\mathbb R},Jv_{\mathbb R}].
$$
右边非负，所以在复切空间上非负，给出 Levi 拟凸性。这里没有说任意定义函数的**全空间**实 Hessian 都半正定；用的是这一种从凸图得到的定义函数。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 在原点 $\partial\rho(v)=v_w$，复切条件是 $v_w=0$。整个 Levi 形式为 $|v_z|^2-\alpha|v_w|^2$，其在复切空间限制为 $|v_z|^2$，所以原点强拟凸，但整个型有负方向。换成 $\rho_K=\rho+K\rho^2$ 后，按定理 7.5 的公式，整个型为
$$
|v_z|^2+(2K-\alpha)|v_w|^2.
$$
取 $K>\alpha/2$ 恰能使它正定。到二阶为止，$\rho^2=(w+\bar w)^2$ 加上三阶及以上项，所以
$$
\rho_K
=2\Re(w+Kw^2)+|z|^2+(2K-\alpha)|w|^2+o(|z|^2+|w|^2).
$$
因此可以取 $P=w+Kw^2$。它的实部在足够小的 $\overline D\setminus\{0\}$ 中严格为负，便可用 $e^P$ 取局部峰值，用 $1/P$ 给出域内趋近边界点时的无界函数。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 令 $\rho=\Re w-|z|^{2m}$。在原点，$\partial\rho(v)=v_w/2$，所以复切空间为 $v_w=0$；$|z|^{2m}$ 对 $z$ 的混合导数是 $m^2|z|^{2m-2}$，在 $m\ge2$ 时于原点为零，故复切 Levi 型为零。

仿照例 7.6，选 $r>0$、$0<s<r^{2m}$。在 $|\zeta|=r,\,|w|<s$ 时有 $\Re w<s<|\zeta|^{2m}$，所以用这一圈上的原值
$$
F(z,w)=\frac1{2\pi i}\int_{|\zeta|=r}\frac{f(\zeta,w)}{\zeta-z}\,d\zeta
$$
可在 $|z|<r,\ |w|<s$ 得到全纯函数。对于其中 $\Re w<0$ 的点，一变量 Cauchy 公式给 $F=f$。在双圆盘与 $D_m$ 的交集中，把 $w$ 直线移到 $-s/2$ 时，实部保持低于 $|z|^{2m}$；因此交集连通，恒等原理将相等推到整个交集。$F$ 便是越过原点的延拓。

定理 7.5 要求复切型**正定**，零型不满足这个前提。况且本例靠近原点、$z\ne0$ 的边界点上仍有负的 Levi 方向：切条件允许 $v_z\ne0$，而 $\mathcal L_\rho(v)=-m^2|z|^{2m-2}|v_z|^2<0$。所以也不能把原点的一次零读数理解为整个边界邻域都 Levi 拟凸。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 令 $F=(w_1w_2-z,w_1+w_2-3)$，基点处对 $(w_1,w_2)$ 的导数矩阵为 $\left(\begin{smallmatrix}2&1\\ 1&1\end{smallmatrix}\right)$，行列式为一。因此定理 8.2 给出选定基点处的唯一全纯解。对两式求导后在 $z=2$ 代值，得到 $2w_1'(2)+w_2'(2)=1$ 和 $w_1'(2)+w_2'(2)=0$，故导数分别是 $1,-1$。消去 $w_2$ 得 $w_1^2-3w_1+z=0$。基点处两根为 $1,2$，交换基点意味着换了 $w_1(2)$，所以给出不同的图。显式地取 $s(z)^2=9-4z$、$s(2)=1$ 的局部全纯根，则本题的 $w_1=(3-s)/2,w_2=(3+s)/2$；另一图取相反的根。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 任取 $z_0\ne0$，复数的两个平方根 $w_0,-w_0$ 皆非零，所以 $D_w(w^2-z)=2w$ 在两点都非零。分别用定理 8.2 并缩小到公共的 $z$ 邻域，给出两图；它们的值仍不同，因为可让值域位于互不相交的两个小圆盘。每个 $z$ 的二次方程最多两根，所以这两条图包含该邻域内的全部根。若整个去心圆盘中有全纯 $h$ 满足 $h^2=z$，则 $|h(z)|=|z|^{1/2}$，在原点有界。单变量可去奇点定理给出延拓，延拓在原点为零，且由连续性仍满足 $h^2=z$。这使零阶数满足 $2\operatorname{ord}_0 h=1$，不可能。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 逐式解得 $z_2=z_1^2,w=z_1^3$，所以参数式是 $(t,t^2,t^3)$。对 $(z_2,w)$ 的导数为 $\left(\begin{smallmatrix}1&0\\-z_1&1\end{smallmatrix}\right)$，可逆，图是复曲线。在 $(1,1,1)$，原导数的两行分别为 $(-2,1,0)$ 和 $(-1,-1,1)$，故复切空间是 $\{(s,2s,3s):s\in\mathbb C\}$，也可直接从参数式求导。把第一个函数平方不改变复数等式的零集；但在零集上该函数的导数变为 $2(z_2-z_1^2)D(z_2-z_1^2)=0$。新导数的核只需满足 $h_w=h_1+h_2$，是二复维，不等于这个集合的切空间。命题 8.4 的满秩假设此时不成立。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 依定理 8.2，两者在基点附近分别是 $w=h_1(z)$ 与 $w=h_2(z)$ 的零集。在共同的小乘积邻域内，零集相同及每个 $z$ 对应的唯一值使 $h_1=h_2=:h$。由 (8.2)，$F_j=(w-h(z))V_j$，$V_j$ 全纯且在基点为相应的非零导数 $\partial_wF_j(a,b)$。缩小邻域使两者均不为零，$V_1/V_2$ 就是所求延拓。在基点值为 $\partial_wF_1(a,b)/\partial_wF_2(a,b)$。这里用到了两式均为一重零；同一个零集若有额外重数，其比值可以有真正的极点。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 对 $F=w^2-z^5$，导数行为 $(-5z^4,2w)$，在非原点的零集点非零，故由命题 8.4 该处是复曲线。参数取 $(z,w)=(\tau^2,\tau^5)$。若 $z\ne0$，由方程令 $\tau=w/z^2$，则 $\tau^2=w^2/z^4=z$，并且 $\tau^5=\tau z^2=w$；若 $z=0$，唯一可能是原点，对应 $\tau=0$。连续逆在原点成立是因为 $|\tau|=|z|^{1/2}$。任何通过原点的非常值全纯小曲线，在两个坐标上的零阶数满足 $2\operatorname{ord}_0w=5\operatorname{ord}_0z$，故 $z$ 至少二阶、$w$ 至少五阶，速度为零。复子流形若正维则可取非零速度，若零维则原点孤立，都与此曲线的事实冲突，故原点不为子流形点。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 在原点，$1+z+w$ 为单位，且 $w^2+zw+z^3$ 首一而低阶系数都在 $z=0$ 消失，故由唯一性 $U=1+z+w$、$P=w^2+zw+z^3$。若两根按重数为 $\xi_1,\xi_2$，系数给 $\xi_1+\xi_2=-z$、$\xi_1\xi_2=z^3$。于是 $s_1=-z$、$s_2=(\xi_1+\xi_2)^2-2\xi_1\xi_2=z^2-2z^3$，无须标记两根。由 $e_1=s_1$、$2e_2=e_1s_1-s_2$ 得 $e_1=-z,e_2=z^3$。$w$ 项系数为 $-e_1=z$，常数项为 $e_2=z^3$，正与原式一致。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** 先从 $w^5$ 减去 $w^2 P$，得到 $-a w^3-b w^2$。再减去 $-a P$，剩 $-b w^2+a^2 w+ab$。所以商为 $Q=w^2-a$，余式为 $R=-b w^2+a^2 w+ab$，次数至多二，直接相乘可回到 $w^5$。在 $z=0$ 时 $a,b$ 都为零，除数为 $w^3$，而被除式的零阶数为五，故 $g$ 的常数、一次、二次项都为零，余式整层为零，与公式相合。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 一种分解是 $f=1\cdot w^2$。另一种取 $\widetilde P=w^2(w-1)$、$\widetilde U=1/(w-1)$。两多项式都是首一，两个单位都在原点附近非零，但 $\widetilde P$ 的次数为三，且在 $z=0$ 不是 $w$ 的纯幂。另一方面，若 $f(0,w)$ 在 $0$ 的零阶数为 $m$，$U(0,0)\ne0$，则 $P(0,w)=f(0,w)/U(0,w)$ 也有零阶数 $m$。若 $P$ 是次数 $m$ 的首一多项式，$P(0,w)$ 必恰等于 $w^m$；故低阶系数在零处消失。给定正确次数时，这条归一化在单位条件下自动满足。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 除数的首一部分为 $w-\sin z$，余式只有常数项，代 $w=\sin z$ 得 $R(z)=\cos(\sin z)$。令 $h=\sin z$，有恒等式
$$
\cos w-\cos h=-(w-h)\int_0^1\sin(h+t(w-h))\,\mathrm dt.
$$
因此用原函数 $f$ 作除数的全纯商是 $-e^{-w}\int_0^1\sin(h+t(w-h))\,\mathrm dt$。被积函数全纯且积分区间紧，给出联合全纯函数（在小圆盘积上可用 Cauchy 公式验证）。当 $w=h$ 时商是 $-e^{-h}\sin h$，所以形式上的 $(w-h)^{-1}$ 已被分子的零因子抵消，并无极点。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 两例都没有一次项，故 $s_1=0$。$P_1$ 的积为 $-z$，故 $s_2=s_1^2-2(-z)=2z$；$P_2$ 类似得 $s_2=2z^2$。重根必须同时满足 $P=\partial_wP=0$，由于 $\partial_wP=2w$，两例只能在 $z=0,w=0$，且都是二重根。对 $P_1$，若一个根能作为全纯函数通过 $z=0$，其平方要等于 $z$，与零阶数为整数矛盾；非零参数附近则可用隐函数定理。$P_2$ 的根却可以全纯选为 $w=z$ 及 $w=-z$，在零处值相同而导数不同。幂和不区分根的顺序，两例中都可全纯通过重根层，但这不约束单根是否全纯可选。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 在 $z=0$ 时，被积函数为 $-g(\zeta)/\zeta$。在每条以原点为心的圆周上，$g$ 恒定，角度因子 $e^{-i\theta}$ 的积分为零；原点奇性可积，故 $Tg(0)=0$。当 $|z|>R$，展开 $(z-\zeta)^{-1}=\sum_{\ell\ge0}\zeta^\ell/z^{\ell+1}$，在支撑上一致绝对收敛，可逐项积分。径向性使每个 $\ell\ge1$ 的项角积分为零，仅常数矩留下。因此 $(Tg)(z)=c/(\pi z)$ 在 $|z|>R$ 精确成立；因 $c\ne0$，它不可能有紧支撑。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 两个交叉导数 $\partial_{\bar z_2}\bar z_2$ 与 $\partial_{\bar z_1}\bar z_1$ 都为 $1$，故满足闭条件。对 $u_0=\bar z_1\bar z_2$ 计算得到 $\partial_{\bar z_1}u_0=\bar z_2$ 与 $\partial_{\bar z_2}u_0=\bar z_1$。若 $u$ 是同一个开集上的任意解，则 $\bar\partial(u-u_0)=0$，所以 $h=u-u_0$ 全纯；反过来加上任意全纯 $h$ 不改变两条方程。因此解恰为 $u_0+h$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 固定 $z_2$ 时，$\bar z_1\bar z_2$ 对 $\bar z_1$ 的导数确为 $\bar z_2$，因此可以解那一条方程。但完整方程还要求 $\partial_{\bar z_2}u=0$。若 $u$ 光滑，对第一条再沿 $\bar z_2$ 求导得 $1$，对第二条再沿 $\bar z_1$ 求导得 $0$，和混合偏导可换次序矛盾。等价地，$\bar\partial\alpha=-d\bar z_1\wedge d\bar z_2$ 在每一点都非零。故并非缺少恰当积分常数，而是方向处方本身矛盾。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 第一个系数只有 $\partial_{\bar z_3}$ 可能贡献新的外积因子，导数为 $1$；第二个的对应方向是 $\partial_{\bar z_2}$，导数也为 $1$。重排后 $d\bar z_3\wedge d\bar z_1\wedge d\bar z_2$ 是正号，而 $d\bar z_2\wedge d\bar z_1\wedge d\bar z_3$ 是负号，两项抵消。取
$$
u=-(z_2\bar z_1\bar z_2+\bar z_2\bar z_3)\,d\bar z_1.
$$
对系数沿 $\bar z_2$ 求导为 $-(z_2\bar z_1+\bar z_3)$，沿 $\bar z_3$ 求导为 $-\bar z_2$。按定义新因子先放左边；再把 $d\bar z_1$ 移到最前，两个负号都抵消，恰得给定 $\alpha$。沿 $\bar z_1$ 的导数项因重复外积而为零。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 两个截断仅依赖第二坐标，均不改变输入关于 $z_1$ 的全纯性。沿第二变量积分时，支持一致包含在某一小于原圆盘的紧集上，第十章的求导理由允许把 $\partial_{\bar z_1}$ 带入积分；因它对被积系数给零，故 $\partial_{\bar z_1}U=\partial_{\bar z_1}V=0$。在小圆盘处两截断都是一，因此 (10.2) 给 $\partial_{\bar z_2}U=g=\partial_{\bar z_2}V$。于是 $U-V$ 的两个反全纯导数都为零，由多圆盘 Cauchy 公式所给的光滑判据，它是双变量全纯函数。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 由 $\bar\partial^2=0$，$\alpha$ 闭，且 $\psi$ 本身是一份紧支撑解。定理 11.1 的唯一性迫使 (11.1) 算得的解就是 $\psi$。因为 $\alpha$ 在 $\psi$ 恒为一的原点邻域为零，原点在 $\operatorname{supp}\psi$ 内却不在 $\operatorname{supp}\alpha$ 内。另外，在 $\psi$ 的支撑之外的一切邻域上它及各导数为零，所以 $\operatorname{supp}\alpha\subseteq\operatorname{supp}\psi$。合起来是真包含。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 若 $u$ 紧支撑且 $\partial_{\bar\zeta}u=g$，则 $\zeta^\ell g=\partial_{\bar\zeta}(\zeta^\ell u)$。对两实导数用紧支撑分部积分，得到每个矩均为零。反过来取 $R$ 使 $g$ 支撑于 $|\zeta|\le R$。对 $|z|>R$，(10.1) 的核展开为一致绝对收敛的几何级数，因此
$$
(Tg)(z)=\frac1\pi\sum_{\ell=0}^\infty z^{-\ell-1}
\int_{\mathbb C}\zeta^\ell g(\zeta)\,dA(\zeta)=0 .
$$
于是 $Tg$ 不仅由引理 10.1 解方程，还是所需紧支撑函数。只检验 $\ell=0$ 并不足以排除其他 Laurent 尾项。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 固定 $\ell\ge0$，令 $M_\ell(z')=\int\zeta^\ell a_1(\zeta,z')\,dA(\zeta)$。被积函数在 $\zeta$ 中支撑一致有界，故可带入参数导数。对于 $j\ge2$，闭性给出
$$
\partial_{\bar z_j}M_\ell
=\int \zeta^\ell\,\partial_{\bar\zeta}a_j(\zeta,z')\,dA(\zeta)
=\int\partial_{\bar\zeta}\bigl(\zeta^\ell a_j(\zeta,z')\bigr)\,dA(\zeta)=0.
$$
最后一步是平面紧支撑分部积分。因此 $M_\ell$ 关于 $z'$ 全纯，同时其支撑包含在 $\alpha$ 支撑集的有界投影中。因为 $n-1\ge1$，这个投影的外部含非空开集，恒等原理使 $M_\ell$ 恒为零。这独立解释了一维尾项为何被兼容条件消掉。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 去掉闭壳后，剩下 $\{\|z\|<1\}$ 和 $\{2<\|z\|<3\}$，这两个非空开集相互分离。各部分上的常函数均全纯，故在不连通补集上拼成的 $f$ 是全纯函数。若它延拓到连通的半径三开球，则由内侧开球上的值为零和恒等原理，延拓必须处处为零；但它在外侧环形区域应为一，矛盾。缺失的前提正是 $\Omega\setminus K$ 连通，并非 $K$ 不够小或不光滑。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 若 $p$ 为某个全纯函数 $f$ 的孤立零点，取充分小的开球 $B$ 绕 $p$，使 $f$ 在 $B\setminus\{p\}$ 无零点。$1/f$ 在穿孔球内全纯，穿孔球连通，故定理 11.2 给其在 $B$ 上的全纯延拓 $G$。在非空开集 $B\setminus\{p\}$ 有 $fG=1$，于是按恒等原理在整个 $B$ 成立；然而 $f(p)G(p)=0$，矛盾。多个函数时，一个函数可能在不属于公共零集的点上单独为零，没有可逐分量应用的倒数。例如坐标函数 $z_1,\ldots,z_n$ 的公共零集恰为原点，但各自的零集是一张超平面。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 取 $\alpha=(2,1)$，在多圆盘的平方范数为 $\pi^2/((2+1)(1+1))=\pi^2/6$；在球上的平方范数为 $\pi^2\,(2!1!)/(2+3)!=\pi^2/60$。相应的归一化是 $(\sqrt6/\pi)z_1^2z_2$ 和 $(\sqrt{60}/\pi)z_1^2z_2$。球的积分域更小，同一个单项式的平方范数也更小。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 用 (12.3) 和 $K_{\mathbb D}(z,w)=\pi^{-1}(1-z\bar w)^{-2}$，最大值为 $\sqrt{K(1/2,1/2)}=4/(3\sqrt\pi)$。取 $f(z)=K(z,1/2)/\sqrt{K(1/2,1/2)}=\frac{3}{4\sqrt\pi}(1-z/2)^{-2}$。其平方范数为一（因核的平方范数等于对角值），在 $z=1/2$ 的取值便是上述上界。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 核的展开为 $\pi^{-2}\sum_{j,k\ge0}(j+1)(k+1)z_1^j z_2^k\bar w_1^j\bar w_2^k$。固定 $z\in\mathbb D^2$ 后，在全部 $w\in\mathbb D^2$ 这个级数一致绝对收敛，可乘 $w_1^2w_2$ 并逐项积分。角度积分迫使 $(j,k)=(2,1)$，留下系数 $(3\cdot2)/\pi^2$ 乘 $\|w_1^2w_2\|_2^2=\pi^2/6$，结果恰是 $z_1^2z_2$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 多圆盘的对角值在原点为 $1/\pi^2$，球的是 $2/\pi^2$。它们恰各等于体积的倒数：取 $\alpha=0$ 的积分分别给 $\pi^2,\pi^2/2$，只有常数基函数在零点非零。但体积和核值都取决于坐标缩放。例如圆盘 $\mathbb D$ 与 $2\mathbb D$ 由倍乘双全纯等价；通过常数项范数，它们的原点核值分别为 $1/\pi$、$1/(4\pi)$。所以原点的数值差不单独排除等价。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 大域中任取 $\|f\|_{L^2(\Omega_2)}\le1$ 的全纯函数。限制到小域不改 $f(w)$，并使平方积分不增，因而它在 (12.3) 的小域上确界的可选范围中。对大域的 $f$ 取上确界便得所需不等式。取 $\Omega_1=\mathbb D,\Omega_2=2\mathbb D,w=0$，原点核值分别是 $1/\pi$ 与 $1/(4\pi)$，严格大于。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 映射 $F(z)=(z_1/2,z_2/3)$ 把 $P$ 变成单位多圆盘，$J_F=1/6$。由 (13.1)，$K_P(0,0)=1/(36\pi^2)$；由 (13.2)，$G_P(0)=\operatorname{diag}(2/4,2/9)$，行列式为 $1/9$。两者相除为 $4\pi^2$，与单位多圆盘相同。核值、各个度量元都变了，但行列式和核各乘了 $1/36$，在商里消掉。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 从 (13.1) 在 $z=w=0$ 处得到 $K_{\mathbb B^n}(0,0)=|J_F(0)|^2 K_{\mathbb B^n}(a,a)$。两个核值分别为 $n!/\pi^n$ 和 $(n!/\pi^n)(1-\|a\|^2)^{-(n+1)}$，故 $|J_F(0)|^2=(1-\|a\|^2)^{n+1}$，即 $|J_F(0)|=(1-\|a\|^2)^{(n+1)/2}$。这只确定行列式的模，不确定它的复相位或整个导数矩阵。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 设放大倍数 $c$。实维数为四，球体积变为 $c^4\pi^2/2$；令它等于 $\pi^2$，得 $c=2^{1/4}$。映射 $z\mapsto z/c$ 的复行列式是 $c^{-2}$，原点核值变为 $c^{-4}(2/\pi^2)=1/\pi^2$，与多圆盘相同。放大球和单位球双全纯等价，所以其 $\mathcal B=9\pi^2/2$ 仍与多圆盘的 $4\pi^2$ 不同；不可能存在所求等价。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 半径上令 $z=s e_1$，用 $s$ 作参数，式 (13.3) 给 $g_z(e_1)=(n+1)/(1-s^2)^2$，故长度为 $\sqrt{n+1}\int_0^r(1-s^2)^{-1}ds=\sqrt{n+1}\operatorname{artanh}r$。若任意曲线为 $z(t)$，设 $u(t)=\|z(t)\|$，则几乎处处有 $\|z'\|\ge|u'|$；在 $u>0$ 时还有 $|\sum_j\bar z_j z_j'|\ge u|u'|$，这在 $u=0$ 时右侧为零也成立。代入 (13.3)，速度至少是 $\sqrt{n+1}|u'|/(1-u^2)$。积分并将绝对值移至积分外，得到不小于 $\sqrt{n+1}|\operatorname{artanh}u_{\rm end}-\operatorname{artanh}u_{\rm start}|$，恰是半径的长度。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 对积域 $\Omega\times\Gamma$，候选核
$K_\Omega(z,w)K_\Gamma(\zeta,\eta)$ 在 $(w,\eta)$ 的共轭函数是两个 $L^2$ 表示元的积，故在积域平方可积。给定 $f\in A^2(\Omega\times\Gamma)$，与这个核相乘后的积分因 Cauchy–Schwarz 绝对可积，可用 Fubini。先对 $w$ 积分，几乎每个 $\eta$ 的切片都属于 $A^2(\Omega)$，故得 $f(z,\eta)$；对固定 $z$，用 $\Omega$ 内一个小多圆盘的取值平方界并再对 $\eta$ 积分，可知这一切片属于 $A^2(\Gamma)$，再用它的重现公式便得 $f(z,\zeta)$。所以候选核就是积域核。它的对角值相乘、对数相加，复 Hessian 为两个矩阵的块对角直和，故 $\mathcal B$ 也相乘。于是 $\mathbb B^2\times\mathbb D$ 的常数为 $(9\pi^2/2)(2\pi)=9\pi^3$，$\mathbb B^3$ 则为 $(4^3/3!)\pi^3=(32/3)\pi^3$，不相等，排除双全纯等价。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 取 $0<r<1$，在 $|\zeta|\le r$ 上令 $z=\zeta$、$w=e^{-\epsilon}$，其中 $0<\epsilon\le1/4$。这是解析圆盘，且 $e^{-\epsilon}<e^{|\zeta|^2}$，故整盘在域内。在 $|\zeta|=r$ 的边缘，允许的半径是 $e^{r^2}>1$，所以连同 $\epsilon=0$ 的极限边缘也落在固定的域内紧集。中心却趋近 $(0,1)$，是侧面边界点。若有 psh 穷竭，边缘取值一致有上界，次平均不等式使中心值也有上界，中心就不得离开所有紧次水平集，矛盾。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 记 $a=\partial\phi(z)v$。将 $\partial\bar\partial$ 逐项作用于 $e^{2\phi}w\bar w$，除去公共因子 $e^{2\phi}$，得到
$$
|u|^2+2w a\bar u+2\bar w\bar a u
  +|w|^2(4|a|^2+2L_\phi(z;v)).
$$
前四个不含 $L_\phi$ 的项配成 $|u+2wa|^2$，给 (14.4)。沿复切空间，$u=-2wa$，故这一平方为零；在边界 $|w|^2e^{2\phi}=1$，剩下 $2L_\phi(z;v)$。而 $\phi(z)+\log|w|$ 的 Levi 形式只贡献 $L_\phi$，所以两个定义函数在复切上的比例恰为二。法向方向不必满足同一比例，因为那里平方项未必为零。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 写方向为 $(v,u)$。Levi 形式为 $|v|^2+m^2|w|^{2m-2}|u|^2$，复切条件是 $\bar z v+m|w|^{2m-2}\bar w u=0$。在 $w\ne0$ 时两个系数皆正，故在所有非零复切向量上严格正。在 $w=0$ 的边界点，$|z|=1$，复切条件迫使 $v=0$。若 $m>1$，余下的 $w$ 方向系数为零，故这里仅弱拟凸；若 $m=1$，$\partial_w\partial_{\bar w}|w|^2=1$ 即使在零处也成立，于是仍严格正。这对应了单位球没有弱拟凸点。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 在底空间取 $\zeta\mapsto(\zeta,\epsilon,0,\ldots,0)$，其中 $|\zeta|\le1/2$、$0<\epsilon\le1/4$。圆盘避开原点，且整盘模长不超过 $\sqrt{(1/2)^2+(1/4)^2}<1$。边缘的模长至少为 $1/2$，所以留在去心球内固定的紧环带，而中心 $(0,\epsilon,0,\ldots)$ 趋向被去掉的原点。由次平均不等式，这个底域没有连续 psh 穷竭。若 $\Omega_\phi=D\times\mathbb D$ 拟凸，将穷竭限制到闭截面 $w=0$ 就会给出底域的穷竭，同样矛盾。纤维几何不能补上底域自己的缺口。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 直接计算
$$
L_\phi(z;v)=\frac{a}{(1+|z|^2)^2}
          \big((1+|z|^2)|v|^2-|\bar z\cdot v|^2\big).
$$
由 Cauchy–Schwarz，括号在 $v\ne0$ 时至少为 $|v|^2>0$，故 $\phi$ 多重次调和恰在 $a\ge0$。底域 $\mathbb C^n$ 的 $|z|^2$ 是 psh 穷竭，代入 (14.3) 得
$$
|z|^2-\log\big(1-|w|^2(1+|z|^2)^{2a}\big).
$$
当 $a\ge0$ 时这是所需穷竭；当 $a<0$ 时，底域虽拟凸，负 Levi 方向仍由定理 14.1 排除总域的拟凸性。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 令 $s=|z|^2$，范数平方为 $\pi\int_0^1 s^j(1-s)\,ds=\pi/((j+1)(j+2))$。于是核是
$$
\frac1\pi\sum_{j\ge0}(j+1)(j+2)(z\bar\zeta)^j
=\frac2\pi(1-z\bar\zeta)^{-3}.
$$
原点处只剩常量基元，$K(0,0)=2/\pi$，正是 $\|1\|^2=\pi/2$ 的倒数。这一步检验了权没有被除去一个整体常数（从而换了测度的归一化）。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 对 $(0,w)$，$s=1$、$q=|w|^2$，所以
$$
K((0,w),(0,w))=\frac{3-|w|^2}{2\pi^2(1-|w|^2)^3}.
$$
当 $|w|\to1$ 时分子趋于二，主幂次是 $-3$。对 $(z,0)$，$q=0$、$s=1-|z|^2$，故
$$
K((z,0),(z,0))=\frac{3}{2\pi^2}(1-|z|^2)^{-5/2}.
$$
当 $|z|\to1$，主幂次是 $-5/2$。第一个极限点 $w\ne0$，是严格拟凸点；第二个极限点在 $w=0$，是弱点；用了对应的两个不同边界参数，不把两个位置视为拥有同样的切 Levi 形式。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 先在纤维内积 $|w|^{2k}$，得 $\pi(1-|z|^2)^{(k+1)/m}/(k+1)$，再沿底圆盘令 $s=|z|^2$，得到
$$
\|z^j w^k\|^2=\frac{\pi^2}{k+1}\int_0^1s^j(1-s)^{(k+1)/m}\,ds .
$$
对于 $m=2,j=1,k=1$，指数是 $1$，后一个积分为 $\int_0^1 s(1-s)ds=1/6$，故结果为 $\pi^2/12$。如果把权指数误用成 $k/m$，这里就会得到不同的 Beta 积分，不能与直接纤维面积核对。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 权指数记为 $\alpha_k=2(k+1)$。对平面的高斯权 $e^{-\alpha_k|z|^2}$，极坐标与 $s=\alpha_k|z|^2$ 给
$$
\int_{\mathbb C}|z|^{2j}e^{-\alpha_k|z|^2}\,dA
=\frac{\pi j!}{\alpha_k^{j+1}}.
$$
因此由角向正交与 Taylor 展开，底域核为 $K_k(z,\zeta)=\frac{\alpha_k}{\pi}e^{\alpha_k z\bar\zeta}$。置 $q=e^{2z\bar\zeta}w\bar\eta$，由于两点是内点，
$$
|q|< e^{2\Re(z\bar\zeta)-|z|^2-|\zeta|^2}=e^{-|z-\zeta|^2}\le1.
$$
故整域核为
$$
\frac{2}{\pi^2}e^{2z\bar\zeta}\sum_{k\ge0}(k+1)^2q^k
=\frac{2}{\pi^2}e^{2z\bar\zeta}\frac{1+q}{(1-q)^3}.
$$
无界底域不妨碍这个分解；高斯权正是纤维体积在底变量中附带的因子。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 令纤维坐标均为零时，(15.2) 仅留下 $k=0$，故核为 $K_0(z,\zeta)/\pi$，底域权是 $R^2$。在两纤维坐标处各求一次所给导数，然后置零，恰好留下 $k=1$，所以混合导数为 $2K_1(z,\zeta)/\pi$，底域权是 $R^4$。局部一致收敛保证这里的幂级数可按变量提系数。比如单位二维球的底圆盘，$R^2=1-|z|^2$，两个加权核由 (15.3) 分别给 $2/(\pi(1-z\bar\zeta)^3)$ 与 $3/(\pi(1-z\bar\zeta)^4)$，它们并不相同。把整域核误当积域核，会漏掉权随纤维次数改变这一点。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 三个系数为 $1,2,-1$，所以 Hardy 范数平方是 $1+4+1=6$。边界值是 $1+2\zeta_1-\zeta_1\zeta_2$；常数项没有径向误差，另两项的次数分别为一和二。正交性给
$$
\|f(r\cdot)-f^\partial\|_2^2=4(1-r)^2+(1-r^2)^2.
$$
取 $r=1/2$，得到 $1+9/16=25/16$。也可直接写出误差为 $-\zeta_1+(3/4)\zeta_1\zeta_2$，两项平方和给同一结果。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 系数是 $a^m b^n$（$m,n\ge0$），所以
$$
\|f\|_{H^2}^2=\left(\sum_{m\ge0}|a|^{2m}\right)
              \left(\sum_{n\ge0}|b|^{2n}\right)
=\frac1{(1-|a|^2)(1-|b|^2)}
$$
在两参数绝对值都小于一时成立。若 $|a|=1$，但 $|z_1|<1$，仍有 $|az_1|<1$，所以该因子没有盘内极点。可是系数在 $n=0$ 的一列的绝对值全是一，使其平方不可和，故不在 $H^2$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** $f(0)=0$ 就是常数系数为零。在这个闭子空间中，$f(w)=\langle f,S_w-1\rangle$，因为从原核 $S_w$ 去掉常数项不会改变与 $f$ 的内积。这里 $S_w(w)=(3/4)^{-1}(8/9)^{-1}=3/2$，故
$$
\|S_w-1\|^2=S_w(w)-1=1/2 .
$$
Cauchy–Schwarz 得所求最大值为 $1/\sqrt2$。取 $f=\sqrt2(S_w-1)$，其范数是一、常数项为零，并在 $w$ 给出 $\sqrt2(3/2-1)=1/\sqrt2$，所以达到界。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** $\zeta_1^{-1}$ 与 $\zeta_1\zeta_2^{-1}$ 分别含负的一号和二号指数；对任一非负多重指标环面单项式作内积，至少在那个坐标留下非零指数，积分为零。这两项因指数向量不同彼此也正交，各自范数是一。剩余 $1+3\zeta_1^2$ 已在闭子空间中，故由平方范数的正交分解，它是唯一最佳近似，平方误差为二。对应全纯函数是 $1+3z_1^2$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 在归一化多圆盘面积下，单项式彼此正交，平方范数权重为 $\prod_j(\alpha_j+1)^{-1}\le1$。对 Taylor 部分和先积分，再按系数求和，得到 $\|f\|_{A^2}^2\le\|f\|_{H^2}^2$；对于一般全纯函数，等式中的面积权重也可由逐个内圆盘相位积分再把半径推到一得到，允许和为无穷。题给函数在域内局部绝对收敛，而
$$
\|f\|_{H^2}^2=\sum_{n\ge1}\frac1n=\infty,\qquad
\|f\|_{A^2}^2=\sum_{n\ge1}\frac1{n(n+1)}=1 .
$$
最后一式将通项拆为 $1/n-1/(n+1)$ 后相消。因此包含是严格的。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** $d=3,\alpha=(1,2,1),|\alpha|=4$，所以 $m_\alpha=(2!)(1!2!1!)/6!=1/180$。体积归一化的 Bergman 权重为 $3m_\alpha/(3+4)=1/420$。逐个乘坐标后，公式 (17.3) 给三个平方范数比例 $2/7,3/7,2/7$。它们的和为一，与球面上三坐标模平方之和为一相符。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 若 $a_j$ 是 $z_j$ 的系数，则 $\partial_j f(0)=a_j$，而球的范数包含一项 $\sum_j|a_j|^2/d$，其他幂的贡献非负。故
$$
\left|\sum_j b_j a_j\right|
\le\left(d\sum_j|b_j|^2\right)^{1/2}\|f\|_{H^2}.
$$
记 $\|b\|=(\sum_j|b_j|^2)^{1/2}$；当 $b\ne0$ 时，$f(z)=\sqrt d\sum_j\bar b_jz_j/\|b\|$ 范数为一且给出 $\sqrt d\,\|b\|$，故这是准确范数。若 $b=0$，泛函为零。多圆盘的每个 $z_j$ 权重都是一，同一证明给范数 $\|b\|$，把该极值函数里的 $\sqrt d$ 改为一即可。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 对任意多重指标，(17.3) 的比例 $(\alpha_j+1)/(d+|\alpha|)$ 不超过一，各单项式经坐标乘法后仍互相正交，所以对任意函数的算子范数至多一。取 $\alpha=n e_j$（$e_j$ 为第 $j$ 个坐标指标），比例 $(n+1)/(d+n)\to1$，故范数正好一。取常数时比例只有 $1/d<1$，所以不是等距映射。再取另一个坐标 $\ell\ne j$ 的 $\alpha=n e_\ell$，比例变成 $1/(d+n)\to0$，故不可能给所有函数一个正的统一范数下界比例。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 系数只在 $\alpha=(n,0,\ldots,0)$ 非零且等于一。若 $d=1$，Hardy 权重恒为一，Bergman 权重为 $1/(n+1)$，所以两种范数平方都发散。对 $d\ge2$，给定积分式与 (17.1) 给
$$
m_{n e_1}=(d-1)\int_0^1 t^n(1-t)^{d-2}\,dt .
$$
和与非负积分可交换。使用 $\sum_{n\ge0} t^n=(1-t)^{-1}$，得到 Hardy 范数平方 $(d-1)\int_0^1(1-t)^{d-3}\,dt$：$d=2$ 发散，$d\ge3$ 等于 $(d-1)/(d-2)$。Bergman 权重为
$$
\frac{d\,n!(d-1)!}{(n+d)!}
=d\int_0^1 t^n(1-t)^{d-1}\,dt .
$$
同样交换求和和积分得到 $d\int_0^1(1-t)^{d-2}\,dt$，在 $d\ge2$ 有限且等于 $d/(d-1)$。这些计算使用的是球内的体积概率测度，不额外带面积常数。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 路径上 $\|w\|^2=r^2$，每个坐标的模平方是 $r^2/d$。因此球的 Hardy 取值范数平方是 $(1-r^2)^{-d}$，在 $r\uparrow1$ 时发散；多圆盘的相应读数是 $(1-r^2/d)^{-d}$，趋于有限的 $(1-1/d)^{-d}$。路径终点虽到达球面，对 $d>1$ 仍在多圆盘内部。更重要的是，两个取值泛函是对不同 Hardy 单位球取上确界：一个用球面测度，另一个用环面测度。域的包含并不意味着这两个单位球相同，所以两个结果不矛盾。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解 18.1。** 对任意 $z,w$ 与 $0<t<1$，全纯圆盘 $g(\zeta)=z+\frac{\zeta}{t}(w-z)$ 将 $0,t$ 分别送到 $z,w$。其像无需落在某个固定有界域，因为目标是 $\mathbb C^n$。于是 $0\le k_{\mathbb C^n}(z,w)\le\rho(0,t)=\operatorname{artanh}t$，令 $t\downarrow0$ 得零。由 $0\le c\le k$，$c_{\mathbb C^n}$ 也恒为零。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解 18.2。** 记 $s=\sqrt{1-r^2}$。因为 $\langle b,a\rangle=0$，有 $\Phi_a(b)=(r,-sr)$，其范数为 $\eta=r\sqrt{2-r^2}$，满足 $\eta<1$（因 $1-\eta^2=(1-r^2)^2>0$）。所以 $k_{\mathbb B^2}(a,b)=\operatorname{artanh}\eta$。取单位向量 $e=(r,-sr)/\eta$，圆盘 $\zeta\mapsto\Phi_a(\zeta e)$ 在 $0,\eta$ 分别到达 $a,b$；这段的长恰是所求距离。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解 18.3。** 标量函数 $\langle g(\zeta),e\rangle$ 由 Cauchy–Schwarz 取值在圆盘，固定零并把 $r$ 送到 $r$，故 Schwarz 引理的取等情形迫使它等于 $\zeta$。令 $h(\zeta)=g(\zeta)-\zeta e$，则正交性给 $\|h(\zeta)\|_2^2\le 1-|\zeta|^2$。对任一固定圆盘内点和充分大的 $R<1$，每个分量在 $|\zeta|=R$ 上的模不超过 $\sqrt{1-R^2}$，最大模原理把这个界推到圆内。令 $R\uparrow1$ 得各分量皆零，故 $g(\zeta)=\zeta e$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解 18.4。** 定义 $P(z)=\langle\Phi_a(z),e\rangle$。它是球到圆盘的全纯映射，且 $P(j(\zeta))=\langle\zeta e,e\rangle=\zeta$，因为 $\Phi_a$ 为对合。对任意 $\alpha,\beta$，$j$ 的收缩给 $k_{\mathbb B^n}(j(\alpha),j(\beta))\le\rho(\alpha,\beta)$；用 $P$ 的收缩及左逆等式得反向不等式，所以为等距。因球上两种距离相同，对 Carathéodory 距离结论也成立。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解 18.5。** 将 $0,z$ 放入 $F$ 的收缩不等式，得 $\operatorname{artanh}\|F(z)\|_2\le\operatorname{artanh}\|z\|_2$，故模长收缩。例 $F(z_1,z_2)=(z_1,z_2^2)$ 非线性，但 $\|F(z)\|_2^2=|z_1|^2+|z_2|^4\le\|z\|_2^2<1$，在 $z_2=0$ 时处处取等。沿一条直线取等不迫使球到自身的映射处处线性。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解 19.1。** 同一个点 $(t,t)$ 的欧氏范数是 $\sqrt2\,t$、最大范数是 $t$，所以两域中的距离依次为 $\operatorname{artanh}(\sqrt2\,t)$ 与 $\operatorname{artanh}t$。前者严格较大。全纯包含映射的方向是 $\mathbb B^2\hookrightarrow\mathbb D^2$，故应当从球的较大读数缩到多圆盘的较小读数，所得恰与收缩方向一致。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解 19.2。** 在球中，$e_1$ 平行于 $a$，而 $e_2$ 正交，式（19.2）给出 $1/(1-r^2)$ 与 $1/\sqrt{1-r^2}$。在多圆盘中，两个数则是 $1/(1-r^2)$ 与 $1$。若有比例，第一对强制比例为一；但第二对因 $r\ne0$ 而不等。所以在同一坐标下不是常数倍。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解 19.3。** 可取 $g_1(\zeta)=(\zeta,\zeta/4)$ 与 $g_2(\zeta)=(\zeta,\zeta^2/2)$。二者均取值多圆盘，满足给定的两个端点，又显然不同。第一坐标投影是二者的左逆，故各自的距离收缩和第一投影的收缩合起来迫使所有点对等距。单位球中，若 $g(0)=0$ 且 $g(r)=r e$（$r=\|g(r)\|_2>0$），在相同归一化下练习 18.3 却强制 $g(\zeta)=\zeta e$。多圆盘的第二坐标可独立变化，球的欧氏平方和则会在圆周上把剩余分量压到零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解 19.4。** 迭代 $N$ 次得到 $(z_1,z_2+Nc z_1^2)$，因为第一分量从不改变。若整个映射将多圆盘送入自身，则所有迭代均应如此。取任一固定 $0<|z_1|<1$、$z_2=0$，第二分量的模随 $N$ 无界，矛盾。这正是引理 19.3 的首个非线性项累计机制在本例的精确形式；一般情形不能固定其他分量不动，故改用同次系数的 Cauchy 上界。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解 19.5。** $T=DH(0)$ 是复线性等距，故单射；定义域与值域同维，所以满射。由定理 19.4 证明中的对偶极点论证，$T$ 只有逐坐标相位与置换，因而 $T^{-1}$ 也把多圆盘送到它自身。$T^{-1}\circ H$ 是全纯自映射，固定零且导数为 $I$。Cartan 唯一性没有要求这个复合预先满射，因此它必是恒等，得 $H=T$ 并顺带推出满射。

</div>

## 第二十章

[返回章末习题](20_global_laurent_series_and_logarithmic_convex_extension.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 若两点 $x,y$ 的和有限，记 $A_\alpha=|c_\alpha|e^{\langle\alpha,x\rangle}$、$B_\alpha=|c_\alpha|e^{\langle\alpha,y\rangle}$。在 $(1-t)x+ty$ 的每项为 $A_\alpha^{1-t}B_\alpha^t$。当 $0<t<1$，Hölder 不等式给
$$
\sum_\alpha A_\alpha^{1-t}B_\alpha^t
\le\Big(\sum_\alpha A_\alpha\Big)^{1-t}\Big(\sum_\alpha B_\alpha\Big)^t<\infty .
$$
端点已假定有限，故该集合凸。若在二变量中仅取 $c_{(k,k)}=2^{-k}/k^2$、$k\ge1$，则和在 $x+y\le\log2$ 时有限，超过直线后通项不再趋零。确实可包含一整条边界，因而未必开。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** 把第二对数坐标除以 $2$，恰得到例中的两臂，所以凸包为 $x<1$、$y<2$、$2x+y<2$。最后一个不等式等价于 $|z_1^2z_2|<e^2$。函数
$$
f(z_1,z_2)=\frac1{1-e^{-2}z_1^2z_2}
$$
在凸包内全纯。对数边界点 $(1/2,1)$ 对应正半径点 $(e^{1/2},e)$。固定第一坐标，从第二坐标的较小实值趋近这个点，分母趋零而分子不变，所以不能在那里全纯延拓。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 记 $w=z_1z_2$。在 $|w|<1$，
$$
(1-w)^{-1}=\sum_{k\ge0}w^k=\sum_{k\ge0}z_1^kz_2^k .
$$
故只有 $(k,k)$、$k\ge0$ 的系数为 $1$。在 $|w|>1$，
$$
(1-w)^{-1}=-w^{-1}(1-w^{-1})^{-1}=-\sum_{k\ge1}z_1^{-k}z_2^{-k}.
$$
故只有 $(-k,-k)$、$k\ge1$ 的系数为 $-1$。给半径取对数，两个允许区域位于 $x+y=0$ 的两侧，中间没有共同开盒可将 Laurent 系数粘在同一个连通域内。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 对指数 $(-2,3)$ 应选角 $(-1,2)$，式 (20.1) 给 $|c_{(-2,3)}|\le A e^{-8}$。一般指数 $(u,v)$ 选第一坐标与 $u$ 同号、第二坐标与 $v$ 同号的角，得 $|c_{(u,v)}|\le A e^{-|u|-2|v|}$。在题给小盒中，单项式的模至多 $e^{|u|/2+|v|}$，所以统一总和上界为
$$
A\sum_{u,v\in\mathbb Z} e^{-|u|/2-|v|}
=A\frac{1+e^{-1/2}}{1-e^{-1/2}}\,\frac{1+e^{-1}}{1-e^{-1}} .
$$

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 在 $z=1$，绝对值和是收敛的 $\sum 1/k^2$。在 $0<r<1$ 可逐项求导，
$$
F'(r)=\sum_{k\ge1} r^{k-1}/k .
$$
任取有限项和，它随 $r\uparrow1$ 趋到对应调和部分和；这些部分和无上界且所有项非负，所以 $F'(r)$ 趋正无穷。若 $F$ 延拓全纯，导数在 $1$ 附近连续并局部有界，矛盾。单位圆盘去掉零点的对数区域 $x<0$ 已凸，绝对收敛边界点 $x=0$ 不在开凸包内，故定理未许诺延拓到那里。

</div>

## 第二十一章

[返回章末习题](21_reinhardt_holomorphic_hulls_and_boundary_obstructions.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** 由定理 21.2，凸包是 $0\le x\le1,\ y=2x$ 的整条对数线段上所有相位的并。单项式 $z_2/z_1^2$ 在 $K$ 上模为 $1$，故凸包上 $y-2x\le0$；其逆 $z_1^2/z_2$ 同样给 $2x-y\le0$。用 $z_1$ 与 $z_1^{-1}$ 又可从两侧限制 $0\le x\le1$，而环面最大模的对数凸性已保证所有中间环面确实填入。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 三个对数点的实凸包是闭三角形 $x\ge0,\ y\ge0,\ x+2y\le2$，其整个相位逆像就是全纯凸包。单项式 $z_1z_2^2$ 在任一环面上的模为 $e^{x+2y}$，在 $K$ 上最大为 $e^2$。题给点的指数为 $1+2(3/4)=5/2>2$，故所有对应相位都被这个单项式排除。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** 取 $m_k=(-\lfloor\sqrt2\,k^2\rfloor,k^2)$，定义
$$
F(z_1,z_2)=\sum_{k\ge1}z_1^{-\lfloor\sqrt2\,k^2\rfloor}z_2^{k^2}.
$$
各项的模的对数是 $k^2(y-\sqrt2 x)+(\sqrt2 k^2-\lfloor\sqrt2 k^2\rfloor)x$。在域内任一紧集上，第一项至多 $-\delta k^2$，第二项绝对值至多 $\sup|x|$，所以级数正规收敛。在题给路径上，各项是 $e^{-tk^2}$，均正，且对每个固定 $k$ 趋于 $1$。任意长的有限部分和提供发散下界，故 $F$ 不能延拓过 $q$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 在 $(\mathbb C^*)^2$ 中，正一次幂 $z_j$ 强制 $|z_j|\le r_j$，负一次幂 $z_j^{-1}$ 强制 $|z_j|\ge r_j$，故凸包恰是 $K$。在 $\mathbb C^2$，负幂已不是允许测试。坐标函数只把凸包限制在闭多圆盘 $|z_j|\le r_j$；对任一整函数逐坐标用最大模原理，先把一维的内点推到边界，再把另一维推到边界，得闭多圆盘内的值均不超过在 $K$ 上的最大模。故 $\mathbb C^2$ 中凸包是整个闭多圆盘。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** 写 $\omega=q_1q_2$，取 $F_q(z)=1/(1-z_1z_2/\omega)$。因为域内 $|z_1z_2/\omega|<1$，分母不为零；在路径 $(r q_1,q_2)$ 上，$r\uparrow1$ 时值为 $1/(1-r)$，故不能延拓过 $q$。同一边界上的点 $(-q_1,q_2)$ 使分母成为 $2$，因此原分式在此点邻域已全纯。逐点障碍依赖边界点的相位，不能用这个单个几何级数挡住整条边界；推论 21.4 用可数个稠密条件另造一个函数才做到这一点。

</div>


## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解。** 令 $w=\zeta-z$。在一维，$W_z=(\partial_x+i\partial_y)/w$，故
$$
\frac1{2\pi}\iota_{W_z}(dx\wedge dy)
=\frac{dy-i\,dx}{2\pi w}
=\frac{d\zeta}{2\pi i(\zeta-z)}.
$$
又 $W_z(f)=2\partial_{\bar\zeta}f/(\zeta-z)$，所以式（22.3）中被减去的体积项为 $\pi^{-1}\int_\Omega \partial_{\bar\zeta}f(\zeta)(\zeta-z)^{-1}\,dx\,dy$。这给出边界 Cauchy 项减去体积 Cauchy–Green 项。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解。** 在边界 $f=1$，且 $\beta_0=d\sigma_S$，故边界项等于一。因为 $\partial_{\bar\zeta_j}f=\zeta_j$，分子 $\sum_j\bar\zeta_j\zeta_j=|\zeta|^2$。体积项用极坐标化为
$$
\frac{2}{\omega_{2d-1}}\int_{\mathbb B^d}|\zeta|^{2-2d}\,dV
=2\int_0^1 r^{2-2d}r^{2d-1}\,dr=1 .
$$
两者相减为零，恰为 $f(0)$。若误加体积项就会得到二而不是零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解。** 当核的内部点选在球心 $a$，径向部分在 $\partial B(a,R)$ 上的外流密度为 $R^{1-2d}$，旋转部分切向不贡献。所以式（22.3）在全纯情形成为
$$
f(a)=\frac1{\omega_{2d-1}R^{2d-1}}\int_{\partial B(a,R)}f(\zeta)\,dS(\zeta).
$$
若 $f(a+w)=Q(w)$，$Q$ 是次数 $m>0$ 的全纯齐次多项式，则旋转 $w\mapsto e^{it}w$ 保持球面测度，且把 $Q(w)$ 乘以 $e^{imt}$。选择一个使因子不等于一的角度，积分只能为零。这也等于 $Q(0)$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解。** 全纯部分 $\zeta_2$ 由式（22.3）精确重现为 $z_2$。对共轭部分，由命题 22.3 得 $2M(\bar\zeta_1)(z)=2(d-1)\bar z_1/d+O(|z|^2)$。所以合起来自身无常数项，一阶项为 $z_2+2(d-1)\bar z_1/d$，不是复线性的。一方面 $S$ 核重现全纯单项式，另一方面 $\bar\zeta_1$ 与全纯单项式闭张成正交，因此 Szegő 投影只保留 $z_2$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解。** 对一个半径 $s$ 的球面，用它自己的外法向：若 $|z|<s$，去掉以 $z$ 为中心的小球后应用引理 22.1 与 Stokes，球面通量为一；若 $|z|>s$，核在整球上闭且无奇点，故通量为零。环域的边界积分等于外球通量减去内球通量。若 $|z|<r$，结果是 $1-1=0$；若 $r<|z|<R$，结果是 $1-0=1$。在内球面上，环域的外法向指向空洞，即小球自身外法向的反向。若错把内球面的通量加上，第一种情形会给出二，与核在整环域闭合矛盾。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解。** 在单位圆，$1-z\bar\zeta=(\zeta-z)\bar\zeta$，模为 $|\zeta-z|$，故 $P_S(z,\zeta)=(1-|z|^2)/|\zeta-z|^2$。这里面积测度已概率归一化，所以刚好是圆盘实 Poisson 密度的概率测度版本。命题 23.1 直接给全纯的 $\zeta^m$ 延拓为 $z^m$，共轭项延拓为 $\bar z^m$；$m=0$ 两者都为常数一。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解。** 当 $a=r e_1$，核对后 $d-1$ 个坐标的酉变换不变，因此各 $|\zeta_j|^2$（$j\ge2$）的期望相等。又球面上 $\sum_j|\zeta_j|^2=1$，所以
$$
\mathcal P_S(|\zeta_2|^2)(r e_1)
=\frac{1-\mathcal P_S(|\zeta_1|^2)(r e_1)}{d-1}
=\frac1d-\frac{r^2}{d+1}+O(r^4).
$$
而实调和延拓 $|z_2|^2+(1-|z|^2)/d$ 在 $r e_1$ 为 $(1-r^2)/d$。其二次系数 $-1/d$ 与所求的 $-1/(d+1)$ 不同。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解。** 命题 23.1 对每个全纯坐标给 $\mathbb E\,\zeta_j=z_j$，所以 $\mathbb E\,\zeta=z$。由于 $|\zeta|^2=1$，展开平方得到
$$
\mathbb E|\zeta-z|^2
=1-2\operatorname{Re}\langle \mathbb E\,\zeta,z\rangle+|z|^2
=1-|z|^2.
$$
对任意 $t>0$，Markov 不等式给概率不超过 $\min\{1,(1-|z|^2)/t^2\}$。这以二阶矩的形式量化了边界测量向 $z$ 附近集中的程度。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解。** 由式（23.2），$\lambda_a(e_1)=(1+r)/(1-r)$，$\lambda_a(-e_1)=(1-r)/(1+r)$。按式（23.3），两份面积 Jacobian 分别是这两个值的 $d$ 次方。第一坐标公式直接给 $\Phi_a(e_1)=-e_1$、$\Phi_a(-e_1)=e_1$。换面积的链式法则作用于 $\Phi_a\circ\Phi_a=I$，所以两个 Jacobian 的积必须为一；上面的计算确实满足。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解。** 记 $J_{\partial}\Psi$ 为球面面积 Jacobian。对任意连续 $h$，将协变性用于 $g=h\circ\Psi^{-1}$，得到 $\mathcal P_S h(a)=\mathcal P_S(h\circ\Psi^{-1})(\Psi(a))$。右侧积分令 $\eta=\Psi(\zeta)$，所以
$$
\int h(\zeta)P_S(a,\zeta)\,d\sigma_S(\zeta)
=\int h(\zeta)P_S(\Psi(a),\Psi(\zeta))J_{\partial}\Psi(\zeta)\,d\sigma_S(\zeta).
$$
两个密度都连续，若它们在某点不同，就可选择支撑在该点附近的连续非负 $h$，使两边积分严格不同。故两个密度处处相等。这里自同构由酉映射和显式 $\Phi_a$ 合成，保证其边界延拓及 Jacobian 都有定义。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 分别对 $x,y$ 分部积分，复线性组合给
$$
 \int (\partial_{\bar z}u)\bar v e^{-\phi}dV
 =-\int u\,\partial_{\bar z}(\bar v e^{-\phi})\,dV
 =\int u\,\overline{(-\partial_z v+\phi_z v)}\,e^{-\phi}dV.
$$
这里 $\partial_{\bar z}\bar v$ 是 $\partial_z v$ 的共轭，且 $\phi$ 实值；所以 $D^*=-\partial_z+\phi_z$。当 $\phi=\alpha|z|^2$，$\phi_z=\alpha\bar z$。应用乘积法则，$[D,D^*]v=\alpha D(\bar z)v=\alpha v$；因 $D=\frac12(\partial_x+i\partial_y)$，$D(\bar z)=1$，没有多余的因子二。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 这两个右端的系数都是多项式，乘 Gaussian 后都平方可积。第一个却有 $Sf=d\bar z_2\wedge d\bar z_1\ne0$，故若 $Tu=f$，就与分布意义的 $STu=0$ 矛盾。第二个的系数 $z_2$ 全纯，故解可取 $u=\bar z_1 z_2$：只对 $\bar z_1$ 的偏导给出 $z_2$，其他均为零，且此多项式也随 Gaussian 权平方可积。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 先用 $\partial_z|z|^2=\bar z$、$\partial_z|z|^4=2z\bar z^2$，再取 $\partial_{\bar z}$，得到 $A_\phi=a+4b|z|^2$。一维的 $(0,1)$ 形式已经顶阶，$Sf=0$ 自动成立。平方可积 $g$ 对应的估计为
$$
 \|u\|_\phi^2\le\int_{\mathbb C}
          \frac{|g(z)|^2}{a+4b|z|^2}
                         e^{-a|z|^2-b|z|^4}\,dV(z)
               \le a^{-1}\|g\|_\phi^2.
$$
若 $g$ 不是加权空间的零元素，则它在一个正测度集合上非零，而 $a+4b|z|^2>a$ 在除零点外成立，所以这两个上界量之间严格不等。这里比较的是估计给的上界，不声称第一个上界一定达到。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 复 Hessian 是对角矩阵 $\operatorname{diag}(\alpha_j)$，所以逆曲率积分是 $\sum_j\alpha_j^{-1}\|f_j\|_\phi^2$。取 $f=d\bar z_\ell$ 时，$u=\bar z_\ell$ 满足 $Tu=f$。一维 Gaussian 积分给
$$
 \|f_\ell\|_\phi^2=\prod_{j=1}^n\frac{\pi}{\alpha_j},
 \qquad
 \|\bar z_\ell\|_\phi^2=
        \frac1{\alpha_\ell}\prod_{j=1}^n\frac{\pi}{\alpha_j}.
$$
这里第 $\ell$ 个坐标利用 $\int |z|^2 e^{-\alpha_\ell|z|^2}dV=\pi/\alpha_\ell^2$；整项恰等于对应的上界。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 因为 $2\Re h=h+\bar h$，$h$ 全纯、$\bar h$ 反全纯，所以两者的所有混合导数 $\partial_{\bar z_k}\partial_{z_j}$ 均为零，Levi 算子不变。定义 $Uu=e^{-h}u$，其范数满足
$$
 \|Uu\|_{\phi}^{\,2}
 =\int |u|^2 |e^{-h}|^2 e^{-\phi}\,dV
 =\|u\|_{\phi+2\Re h}^{\,2}.
$$
乘 $e^h$ 是逆映射，所以是酉等距。对每个系数，乘子 $e^{-h}$ 光滑且全纯，分布乘积法则给 $\bar\partial(e^{-h}u)=e^{-h}\bar\partial u$；此式也保留弱定义域，因为相应两个加权范数由等距映射对应。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** $K_\alpha(\cdot,w)\in\mathcal F_\alpha^2$，故 $\langle P_\alpha g,K_\alpha(\cdot,w)\rangle_\phi=\langle g,K_\alpha(\cdot,w)\rangle_\phi$；左边再生为 $(P_\alpha g)(w)$。若此值为一，Cauchy–Schwarz 给 $\|g\|_\phi\ge K_\alpha(w,w)^{-1/2}$，取 $g=K_\alpha(\cdot,w)/K_\alpha(w,w)$ 正好达到；且等号迫使 $g$ 与此核向量成比例，所以这是唯一的最小范数选择。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** $z^m\bar z^k$ 与 $z^\ell$ 的内积由角积分判为零，除非 $m=k+\ell$。若 $m<k$，所有非负 $\ell$ 的系数都是零，所以投影为零。若 $m\ge k$，只有 $\ell=m-k$ 可出现，且
$$
 \frac{\langle z^m\bar z^k,z^{m-k}\rangle_\phi}
      {\|z^{m-k}\|_\phi^2}
  =\frac{\pi m!\alpha^{-m-1}}{\pi(m-k)!\alpha^{-(m-k)-1}}
  =\frac{m!}{(m-k)!\alpha^k}.
$$
所以投影是此系数乘 $z^{m-k}$。当 $k=0$ 恢复原全纯多项式。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 由 (25.2)，$u(z)=a(z\bar z-\alpha^{-1})+b\bar z$。整函数系数中的常项和一次项正交，故
$$
 \|u\|_\phi^2=\alpha^{-1}\|az+b\|_\phi^2
             =\pi\left(\frac{|a|^2}{\alpha^3}+\frac{|b|^2}{\alpha^2}\right).
$$
$az\bar z$ 的 Fock 投影只有零次项 $a/\alpha$，减去它不改变 $\bar\partial$。但整个 $az\bar z$ 的 $\bar\partial$ 是 $az\,d\bar z$，删整个项会改变真实右端，不能这么做。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 先对整多项式取
$$
 u=\sum_j\left(\bar z_j p_j-\alpha_j^{-1}\partial_{z_j}p_j\right),
 \qquad
 q=\sum_j\alpha_j^{-1}p_j\,d\bar z_j.
$$
此时 $Tu=f$、$u=T^*q$，故 $u$ 正交于 $\ker T$。由 $\|u\|_\phi^2=\langle u,T^*q\rangle_\phi=\langle f,q\rangle_\phi$，得到精确范数 $\sum_j\alpha_j^{-1}\|p_j\|_\phi^2$。一般整函数系数可先以各坐标的伸缩 $z_j\mapsto\sqrt{\alpha_j}z_j$ 将权重化成标准 Gaussian，故仍可用多项式作平方范数逼近。对逼近差用刚得的范数等式，解在平方空间中收敛；闭性给原方程，正交性给最小范数。伸缩后的点值估计又给紧集上一致收敛及导数一致收敛，所以写下的点态和仍有意义。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 被积指数可以写成
$$
       -\alpha|z|^2+2\Re\Bigl(\sum_j\xi_j z_j\Bigr)
       =-\alpha\left|z-\frac{\bar\xi}{\alpha}\right|^2
                                  +\frac{|\xi|^2}{\alpha}.
$$
因此平移积分给 $\|p\|_\phi^2=(\pi/\alpha)^n e^{|\xi|^2/\alpha}$。因为 $\partial_{z_\ell}p=\xi_\ell p$，(25.2) 给
$$
 u(z)=\left(\bar z_\ell-\frac{\xi_\ell}{\alpha}\right)p(z),\qquad
 \|u\|_\phi^2=\alpha^{-1}(\pi/\alpha)^n e^{|\xi|^2/\alpha}.
$$
直接看配方后的 Gaussian，括号中的平方正是第 $\ell$ 个坐标相对其中心的平方距离，平均值是 $1/\alpha$，也核对了这个范数因子。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

取任意 $\lambda>0$，令 $\phi(z)=\lambda |z|^2$。由于指数衰减强于有限次幂增长，
$$
 \int_{\mathbb C^n}|a|^2 e^{-\lambda |z|^2}\,dV
 \le C^2\int_{\mathbb C^n}(1+|z|)^{2m}e^{-\lambda |z|^2}\,dV<\infty.
$$
最后一项可沿实 $2n$ 维的球坐标检验：径向积分只多出 $r^{2n-1}$，仍被 Gaussian 支配。Levi 矩阵为 $\lambda I$，所以估计中的右端至多是 $\lambda^{-1}$ 乘上述积分，可直接求解。任意增长输入时不能保证这个积分有限，命题 26.1 因而需要逐壳选择权的大小；局部光滑化本身不变。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

取 $h_0=(e^{z_2}-1)/z_1^3$、$h_1=z_1^2z_2$，两项在各自的图上全纯，直接相减得要求的差值。所有解为 $h_0+G|_{U_0}$、$h_1+G|_{U_1}$，其中 $G$ 为任意整函数。因为差值相减为零，任意另一解与这一显式解的差能全纯粘成 $G$。不必令含负幂的一项越过 $z_1=0$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

两组解相减后在所有重叠处一致，定义全空间整函数 $G$。如 $G$ 在某个非空开图上恒为零，由恒等原理和全空间连通性，$G$ 处处为零。若只在一点 $a$ 为零，可以给每张图加上同一个 $G(z)=z_1-a_1$；这样不改差值也不改该点，却在其它点改变解。所以一点相等不够。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

把等式乘上 $z_1^{p-1}z_2^{q-1}$ 再在乘积圆周上积分。这两个额外幂均非负，故先积分 $h_1$ 的第二变量或 $h_2$ 的第一变量时，仍在相应圆盘上全纯，积分都是零。右边变成 $1/(z_1z_2)$，归一化积分为一，矛盾。原来未加权的积分只读 $z_1^{-1}z_2^{-1}$ 的系数；只要 $p$ 或 $q$ 不等于一，它本身读不到题给的单项式，需要挪动读取位置。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

取一族小多圆盘 $U_i$ 覆盖 $D$，每张图都可用局部正合性为 $a$ 找一个光滑解 $v_i$。在重叠处 $f_{ij}=v_i-v_j$ 满足 $\bar\partial f_{ij}=0$，因此全纯；在三重交集上的加法关系由差的代数消去成立。按题设取全纯 $h_i$ 使 $h_i-h_j=f_{ij}$。这时 $v_i-h_i$ 在各重叠上一致，故粘成全局光滑 $u$，且 $\bar\partial u=a$。所以两种全局问题的联系不只是从有解的方程推出可拼接，反向也成立。

</div>

[返回第二十六章习题](26_global_smooth_dbar_and_additive_cousin_gluing.md#习题)

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

在 $U_0$ 取 $h_0=z_1^m$，在 $U_1$ 取 $h_1=1$。即使 $m<0$，$U_0$ 已经去掉 $z_1=0$，所以 $h_0$ 仍全纯且不零。若在重叠处有 $z_1^m=e^A$，沿固定其它坐标的圆周应有
$$
 0=\oint dA=\oint m\,\frac{dz_1}{z_1}=2\pi i\,m,
$$
与 $m\ne0$ 矛盾。解的存在与单个过渡函数能否取对数，是这里两个不同的问题。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

因为 $g$ 处处非零，$d(dg/g)=-g^{-2}dg\wedge dg=0$，故对 (27.3) 取外微分给 $d\omega_i=d\omega_j$。从定义又得到
$$
 d\omega_i=-\sum_\nu d\rho_\nu\wedge\frac{dg_{i,i(\nu)}}{g_{i,i(\nu)}} .
$$
例如在一维用 $g_{01}=z$，选 $\rho_1=\rho_1(r)$，使它在原点附近为一、接近单位圆前为零。令 $\rho_0=1-\rho_1$。则过渡环带上 $\omega_0=-\rho_1\,dz/z$，所以 $d\omega_0=-i\rho'_1(r)\,dr\wedge d\theta$，可非零。沿某条固定径向线段搬运只解一维初值问题，指数积分公式始终适用；不需要不同路径产生同一结果。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

局部方程满足恒等式 $F_0=e^{z_1}F_1$，所以可取 $g_{01}=e^{z_1}$，并用 $h_0=e^{z_1},h_1=1$ 解拼接（反向过渡是 $e^{-z_1}$）。于是 $F=F_0/e^{z_1}=F_1=z_1^2z_2$。即使在 $z_1=0$ 或 $z_2=0$，分母也是处处非零的 $h_i$，没有除零；过渡函数由给定的全纯恒等式确定，不必在零点上先用 $F_0/F_1$ 作定义。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

写 $dH/H=\sum_j a_j(z)dz_j$。它全纯且闭，故 $\partial_k a_j=\partial_j a_k$。取 $C$ 使 $e^C=H(0)$，令
$$
 A(z)=C+\int_0^1\sum_j z_j a_j(tz)\,dt .
$$
参数积分在紧集上一致，且可逐变量微分；用闭性，
$$
 \partial_k A(z)=\int_0^1\left(a_k(tz)+t\sum_j z_j\partial_j a_k(tz)\right)dt
        =[t a_k(tz)]_{0}^{1}=a_k(z).
$$
所以 $d(e^{-A}H)=0$，且原点值为一；由连通性得 $H=e^A$。这条径向线段和积分都在 $\mathbb C^n$ 内；在穿孔重叠上，朝原点收缩会离开区域，闭的一形式也可能有非零圆周周期，正如 $dz_1/z_1$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

记两组非零拼接解为 $h_i,h'_i$。在重叠处 $h_i/h'_i=(g_{ij}h_j)/(g_{ij}h'_j)=h_j/h'_j$，所以这些比值粘成整且处处非零的 $H$。逐张图有
$$
 F'=\frac{F_i}{h'_i}=\frac{h_i}{h'_i}\,\frac{F_i}{h_i}=H F .
$$
这里没有除以可能为零的 $F$。由上一题 $H=e^A$，即得结论；该等式在所有零点处也成立。

</div>

[返回第二十七章习题](27_radial_transport_and_multiplicative_cousin_gluing.md#习题)
