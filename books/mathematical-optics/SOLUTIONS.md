# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1。** 两种介质的折射率相同，按第 1.4 节的直线交点公式，
$$
s_*=3+\frac{1}{1+2}(-1-3)=\frac53.
$$
在这个交点处，两段向量分别为 $(-4/3,-1)$ 和 $(-8/3,-2)$，长度分别为 $5/3$ 和 $10/3$。由定义 1.5，
$$
\sin\theta_1=\frac{-4/3}{5/3}=-\frac45,\qquad
\sin\theta_2=\frac{-8/3}{10/3}=-\frac45.
$$
两个负号都表示向左传播。由于折射率相同，这两个正弦满足式 (1.3)，由命题 1.6 可知该交点确实是唯一最优交点。最小光程为
$$
j(s_*)=\frac32\left(\frac53+\frac{10}3\right)=\frac{15}2.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2。** 取 $P=(4,0)$，则入射向量为 $(4,-3)$，折射向量为 $(3,-4)$，长度均为 $5$。按定义 1.5，两角的正弦分别为 $4/5$ 和 $3/5$。因此，命题 1.6 要求
$$
\frac45=n_2\frac35,
$$
从而唯一可能的值是 $n_2=4/3$。这个值为正，且使式 (1.3) 成立；由同一命题的充分性，$P$ 确为最优交点。最小光程是 $5+(4/3)\cdot5=35/3$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3。** 用 $j_m$ 表示 $n_2=m$ 时的光程函数。由命题 1.4，$j_m'(s_m)=0$；由命题 1.6，$a<s_m<b$。若 $M>m>0$，用式 (1.2) 在原来的极小点处比较两个导数：
$$
j_M'(s_m)-j_m'(s_m)
=(M-m)\frac{s_m-b}{\ell_2(s_m)}<0.
$$
所以 $j_M'(s_m)<0$。命题 1.4 说明 $j_M'$ 严格递增，且 $j_M'(s_M)=0$，故 $s_m<s_M$。

再由式 (1.3)，
$$
b-s_m=\frac{n_1}{m}
       \frac{s_m-a}{\ell_1(s_m)}\,\ell_2(s_m).
$$
其中 $0<(s_m-a)/\ell_1(s_m)<1$，而 $a<s_m<b$ 给出 $\ell_2(s_m)\le\sqrt{(b-a)^2+h_2^2}$。因此
$$
0<b-s_m\le\frac{n_1}{m}\sqrt{(b-a)^2+h_2^2}.
$$
右端趋于零，故 $s_m\to b$。对任意有限的 $m>0$，交点仍严格在 $b$ 的左侧。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4。** 受限问题的唯一极小点是
$$
s_{[L,U]}=\min\{U,\max\{L,s_*\}\}.
$$
若 $s_*\in[L,U]$，全局极小点仍可选，由命题 1.4 的唯一性，受限极小点就是 $s_*$。若 $s_*<L$，由命题 1.4，$j'$ 严格递增且在 $s_*$ 处为零，故在 $[L,U]$ 上处处为正。由中值定理，$j$ 在该区间上严格递增，唯一极小点是 $L$。若 $s_*>U$，则 $j'$ 在 $[L,U]$ 上处处为负，$j$ 严格递减，唯一极小点是 $U$。

由命题 1.6，只有不受限制的极小点 $s_*$ 满足式 (1.3)。因此，受限极小点满足式 (1.3) 当且仅当 $s_*\in[L,U]$，包括 $s_*$ 恰好等于一个端点的情况。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5。** 此时 $j(s)=n_1|s|+n_2\sqrt{(s-b)^2+h^2}$。当 $s<0$ 时，因为 $b>0$，
$$
j'(s)=-n_1+n_2\frac{s-b}{\sqrt{(s-b)^2+h^2}}<0.
$$
当 $s>0$ 时，$j'(s)=g(s)$，其中
$$
g(s)=n_1+n_2\frac{s-b}{\sqrt{(s-b)^2+h^2}}.
$$
这个表达式在 $s=0$ 处也有定义。由命题 1.4 证明中对单个根式项的二阶导数计算，$g'(s)=n_2h^2/((s-b)^2+h^2)^{3/2}>0$，故 $g$ 在 $[0,+\infty)$ 上严格递增。

若 $g(0)\ge0$，则对每个 $s>0$，$j'(s)=g(s)>0$。函数 $j$ 在 $0$ 处连续，利用中值定理在 $0$ 的两侧分别比较函数值，可知 $0$ 是唯一极小点。这里允许 $g(0)=0$，因为严格递增仍保证右侧的导数为正。

若 $g(0)<0$，由于 $g(b)=n_1>0$，连续性和严格递增性给出唯一零点 $s_*\in(0,b)$。函数 $j$ 在 $0$ 的左侧和 $(0,s_*)$ 上均严格递减，并在 $0$ 处连续；在 $(s_*,+\infty)$ 上则严格递增。因此 $s_*$ 是唯一全局极小点。综上，极小点为 $0$ 的充要条件是
$$
n_1\ge \frac{n_2 b}{\sqrt{b^2+h^2}}.
$$
条件不成立时，设 $r=n_1/n_2$、$d=b-s_*>0$。由 $g(s_*)=0$，
$$
r=\frac{d}{\sqrt{d^2+h^2}}.
$$
此时 $0<r<b/\sqrt{b^2+h^2}<1$。平方后取正根，得到 $d=hr/\sqrt{1-r^2}$，故
$$
s_*=b-\frac{h n_1}{\sqrt{n_2^2-n_1^2}}.
$$

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 令 $\mathbf a=(2,-1,2)$，则 $|\mathbf a|=3$。取 $\mathbf n=\mathbf a/3$ 和 $G(r)=F(3r)$，有
$$
u(x,t)=G\!\left(\mathbf n\cdot x-\frac{\beta}{3}t\right).
$$
$G$ 是 $C^2$ 函数，且不是仿射函数，因为若 $G$ 仿射，则 $F(s)=G(s/3)$ 也仿射。由命题 2.2，解的条件是 $|\beta|/3=c$，所以 $\beta=\pm3c$。

标记平面满足 $\mathbf n\cdot x=(\beta/3)t$。时间增加 $\tau$，沿 $\mathbf n$ 的带符号位移就是 $\beta\tau/3$，故法向速度向量为
$$
\frac{\beta}{3}\mathbf n=\frac{\beta}{9}(2,-1,2).
$$
若 $F$ 改为仿射函数，则 $G$ 也仿射。由命题 2.2，任意实数 $\beta$ 都允许。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 按定义 2.4 读取参数，在题设单位下有 $\mathbf k=(3,4,0)$、$k=5$、$\omega=-10$、$\phi=\pi/3$。正振幅与非零波矢使本题属于命题 2.5 的非恒定情形。式 (2.2) 给出唯一的正值 $c=|\omega|/k=2\,\mathrm{m/s}$。同一命题给出
$$
f=\frac{5}{\pi}\,\mathrm{Hz},\qquad
\lambda=\frac{2\pi}{5}\,\mathrm{m}.
$$
由命题 2.7，
$$
\mathbf v_{\mathrm{ph}}
=\frac{-10}{25}(3,4,0)
=\left(-\frac65,-\frac85,0\right)\,\mathrm{m/s}.
$$
原点在 $t=0$ 的相位为 $\pi/3$。跟踪同一张波前，要保持这个实数相位不变，而不是每个时刻重新选择一个同相位平面。因此其方程为 $3x_1+4x_2+10t=0$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 两条初始条件分别要求，对每个 $s\in\mathbb R$，
$$
P(s)+Q(s)=F(s),\qquad -cP'(s)+cQ'(s)=0.
$$
第二式给出 $P'=Q'$。对第一式求导，得到 $P'=Q'=F'/2$。由中值定理，$P-F/2$ 和 $Q-F/2$ 都是常数，两常数之和为零。因此所有剖面对恰为
$$
P(s)=\tfrac12 F(s)+b,\qquad Q(s)=\tfrac12 F(s)-b,\qquad b\in\mathbb R.
$$
反过来，这些剖面对都满足两条初始条件。两项分别是速度参数为 $c$ 和 $-c$ 的 $C^2$ 平面行波，由命题 2.2 各自满足方程，再由命题 2.8 知其和也是解。虽然剖面对可含任意常数，在题设的双行波形式中，和场只有一个：
$$
u(x,t)=\tfrac12\bigl(F(x_1-ct)+F(x_1+ct)\bigr).
$$

若 $F$ 不是仿射函数，假设这个解能写成 $H(\mathbf n\cdot x-vt)$，其中 $\mathbf n$ 为单位向量、$H\in C^2(\mathbb R;\mathbb R)$。令 $t=0$ 并在 $x_1$ 轴上取点，得到 $F(s)=H(n_1s)$，所以 $H$ 也不是仿射函数。命题 2.2 强制 $|v|=c$。然而零初始速度要求 $-vH'(\mathbf n\cdot x)=0$ 对所有 $x$ 成立。因为 $v\ne0$ 且 $\mathbf n\cdot x$ 取遍实数，$H'\equiv0$，与 $H$ 非仿射矛盾。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 两项的波矢分别为 $(k,0,0)$ 和 $(0,k,0)$，角波数均为 $k$，而 $\omega=ck$。由命题 2.5，它们是同一方程的解，由命题 2.8，$w$ 也是解。

固定 $x$，记 $\alpha=kx_1$、$\gamma=kx_2+\delta$。将 $w^2$ 展开，两项平方中的余弦平方在一个周期上的平均值都是 $1/2$，因为 $\cos^2 y=(1+\cos 2y)/2$，其中随时间振荡的部分在 $[0,T]$ 上积分为零。交叉项用恒等式
$$
2\cos(\alpha-\omega t)\cos(\gamma-\omega t)
=\cos(\alpha-\gamma)+\cos(\alpha+\gamma-2\omega t).
$$
右边第二项在 $[0,T]$ 上走过两个完整周期，平均值为零。于是
$$
\frac1T\int_0^T w(x,t)^2\,dt
=\frac{A_1^2+A_2^2}{2}+A_1A_2\cos\bigl(k(x_1-x_2)-\delta\bigr).
$$
由于 $A_1A_2>0$，最大值 $(A_1+A_2)^2/2$ 出现在 $k(x_1-x_2)-\delta=2\pi m$ 的平面上；最小值 $(A_1-A_2)^2/2$ 出现在 $k(x_1-x_2)-\delta=(2m+1)\pi$ 的平面上，均有 $m\in\mathbb Z$。若某处始终读零，均方也为零，因而必须有 $A_1=A_2$，且该处位于最小值平面上。反过来，振幅相等时，这些平面上的两项在所有时刻都相差半周，恰好相消。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 由 $\nabla\Phi=k\mathbf n$、$\Phi_t=-ck$，按散度和旋度的定义求导得
$$
\nabla\cdot\mathbf E=-k(\mathbf n\cdot\mathbf a)\sin\Phi,\qquad
\nabla\times\mathbf E=-k(\mathbf n\times\mathbf a)\sin\Phi,\qquad
\partial_t\mathbf B=ck\mathbf b\sin\Phi.
$$
因为 $k>0$ 且 $\Phi$ 随位置取遍实数，$\sin\Phi$ 不恒为零。命题 2.10 的电场散度方程和 Faraday 方程分别要求
$$
\mathbf n\cdot\mathbf a=0,\qquad
\mathbf b=\frac1c\,\mathbf n\times\mathbf a.
$$
它们既给出了必要条件，也唯一确定了题设形式下的 $\mathbf b$。

现在假设 $\mathbf n\cdot\mathbf a=0$，并按上式取 $\mathbf b$。由于 $\mathbf n\cdot\mathbf b=0$，磁场的散度为零。题给恒等式又给出 $\mathbf n\times\mathbf b=-\mathbf a/c$，所以
$$
\nabla\times\mathbf B=-k(\mathbf n\times\mathbf b)\sin\Phi
=\frac{k}{c}\mathbf a\sin\Phi
=\varepsilon\mu\,\partial_t\mathbf E,
$$
最后一步使用 $\partial_t\mathbf E=ck\mathbf a\sin\Phi$ 和 $\varepsilon\mu=1/c^2$。电场散度方程和 Faraday 方程已由所取的 $\mathbf a,\mathbf b$ 满足，故四条方程都成立。所求条件正是电场振幅没有沿传播方向的分量；$\mathbf a=0$ 时，题设形式下也相应有 $\mathbf b=0$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1。** 第一面有 $1/R_1=0$，第二面有 $R_2=+20\,\mathrm{cm}$。由命题 3.4，
$$
\Phi=(1.50-1)\left(0-\frac1{20\,\mathrm{cm}}\right)
     =-\frac1{40\,\mathrm{cm}},
\qquad f=-40\,\mathrm{cm}.
$$
实物在左侧，故 $u=-60\,\mathrm{cm}$。由命题 3.6，
$$
\frac1v=\Phi+\frac1u
=-\frac1{40\,\mathrm{cm}}-\frac1{60\,\mathrm{cm}}
=-\frac1{24\,\mathrm{cm}}.
$$
所以 $v=-24\,\mathrm{cm}$，$m=v/u=2/5$。像位于镜前，是正立虚像；其横向尺寸是物体的 $2/5$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2。** 设透镜到物面的距离为 $s$，则 $0<s<L$。以透镜平面为坐标原点，$u=-s$，所要求的像距为 $v=L-s>0$。根据命题 3.6，屏上成像等价于
$$
\frac1f=\frac1s+\frac1{L-s}=\frac{L}{s(L-s)},
\qquad\text{即}\qquad
s^2-Ls+fL=0.
$$
判别式为 $L(L-4f)$，所以必须有 $L\ge4f$。反过来，若 $L\ge4f$，两根（重根只计一个位置）为
$$
s_\pm=\frac{L\pm\sqrt{L^2-4fL}}2 .
$$
因为 $f,L>0$，根号内非负且根号的值小于 $L$，故两根都在 $(0,L)$ 内，代回即满足成像式。因此 $L\ge4f$ 也是充分条件。

当 $L=4f$ 时，唯一位置是 $s=v=2f$，此时 $m=-1$。当 $L>4f$ 时，$s_-+s_+=L$，故两位置的放大率分别为 $-s_+/s_-$ 和 $-s_-/s_+$。两像都倒立，倍率的绝对值互为倒数；透镜离物标较近时得到较大的像。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3。** 入射线原本向右会聚，按定义 3.5，$x=u$ 处的点是虚物，物距取正。由命题 3.6，
$$
\Delta=\frac1u-\frac1{20\,\mathrm{cm}}.
$$
当 $u=12\,\mathrm{cm}$ 时，$\Delta=1/(30\,\mathrm{cm})$，所以 $v=+30\,\mathrm{cm}$，像点在镜后光轴上，是实像。

当 $0<u<20\,\mathrm{cm}$ 时，$\Delta>0$，成实像；当 $u>20\,\mathrm{cm}$ 时，$\Delta<0$，成虚像。若 $u=20\,\mathrm{cm}$，则 $\Delta=0$，且轴上物点满足 $\mathbf h_o=\mathbf 0$，故出射线均平行于光轴，无有限像点。发散透镜在第一种情形仍能成实像，是因为入射束原先已经会聚，透镜只减弱了它的会聚程度。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4。** 记 $s=-u>0$，物标高度为 $H$。若虚像在眼前距离 $D$ 处，则 $v=e-D<0$。由命题 3.6，
$$
\frac1s=\frac1f+\frac1{D-e},\qquad
u=-\frac{f(D-e)}{f+D-e},\qquad
m=\frac{D-e}{s}=1+\frac{D-e}{f}.
$$
像到眼的距离是 $e-v=D$，故视角的一阶值为 $mH/D$。裸眼比较视角的一阶值为 $H/D$，因此一阶角放大率为 $1+(D-e)/f$。

若各物点的出射光分别为平行束，按命题 3.6 必有 $\Delta=0$，即 $u=-f$。物标下端的出射光斜率为零，上端的出射光斜率为 $-H/f$。在均匀的镜外介质中，从镜面传播到眼不会改变这两个方向，所以视角的一阶值仍为 $H/f$，角放大率为 $D/f$。令 $e$ 趋于零，这两种调法分别给出 $1+D/f$ 和 $D/f$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5。** 在一个过轴截面里，设光线以高度 $h$ 到达第一面。因入射线经过 $(-a,0)$，其斜率为 $h/a$。命题 3.2 在平面处给出折射率与斜率之积不变，所以板内斜率和出射斜率分别为
$$
p_g=\frac{n_0}{n}\frac h a,\qquad p_+=\frac h a .
$$
光线在板内传播轴向距离 $d$ 后，到达第二面的高度不是 $h$，而是 $h+dp_g$。出射线及其延长线的高度方程为
$$
h(x)=h+ d\frac{n_0}{n}\frac h a+(x-d)\frac h a
    =h\left(1+\frac{d}{a}\frac{n_0}{n}+\frac{x-d}{a}\right).
$$
对不同的入板高度，共同交点只能在括号为零处，也就是轴上的
$$
x_*=-a+d\left(1-\frac{n_0}{n}\right).
$$
由于 $d-x_*=a+d\,n_0/n>0$，交点在出射面左侧，只能由出射线反向延长得到。这一计算在两个横向方向都成立，因为平面的式 (3.1) 对两分量分别成立。

若置 $d=0$，交点回到 $x=-a$。保留厚度时，交点向右移了 $d(1-n_0/n)$。两次折射确实恢复了原来的斜率，但板内传播改变了光线到达第二面的高度；斜率相同的两条直线并不一定重合。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 对给定的 $U$，$\Delta U=-(p^2+\beta^2)U$。由 Helmholtz 方程及 $\beta_{\mathrm H}\ge0$，
$$
\beta_{\mathrm H}=\sqrt{k^2-p^2}.
$$
另一方面，$u=e^{i(px+(\beta-k)z)}$，所以 $\Delta_\perp u=-p^2u$、$u_z=i(\beta-k)u$。式 (4.2) 要求 $-p^2-2k(\beta-k)=0$，从而
$$
\beta_{\mathrm P}=k-\frac{p^2}{2k}.
$$
利用 $p^2=(k-\beta_{\mathrm H})(k+\beta_{\mathrm H})$，得到
$$
\beta_{\mathrm P}-\beta_{\mathrm H}
=\frac{(k-\beta_{\mathrm H})^2}{2k}
=\frac{p^4}{2k(k+\sqrt{k^2-p^2})^2}.
$$
两种复振幅在 $z=0$ 的相位相同。到 $z\ge0$ 时，连续相位差为 $z(\beta_{\mathrm P}-\beta_{\mathrm H})$，它非负，且不超过 $zp^4/(2k^3)$。当 $p=0$，两种轴向波数同为 $k$，相位差为零。当 $p=k$，精确轴向波数为零，正是例 4.2 的掠射情形；傍轴模型却给出 $k/2$，相位差为 $kz/2$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 指数函数不为零，且题设 $a$ 处处非零，所以可将导数除以 $u$。对两个横向坐标分别求两次导数并相加，再对 $z$ 求导，得到
$$
\frac{\Delta_\perp u}{u}=-4b+4b^2r^2,\qquad
\frac{u_z}{u}=\frac{a'}a-b'r^2.
$$
将它们代入 (4.2)。所得表达式是 $r^2$ 的一次多项式，要求它对所有 $r\ge0$ 为零，常数项和一次项必须各为零。因此
$$
\frac{a'}a=-\frac{2i}{k}b,\qquad
b'=-\frac{2i}{k}b^2.
$$
由 $b\ne0$，第二式给出 $(1/b)'=2i/k$。在所给区间内从 $0$ 积分到 $z$，得
$$
\frac1{b(z)}=w_0^2+\frac{2iz}{k}=w_0^2s(z),
\qquad s(z)=1+\frac{iz}{z_R},\quad z_R=\frac{kw_0^2}{2}.
$$
两条微分式还给出 $a'/a=b'/b$，故 $(a/b)'=0$。用初值得 $a/b=A_0w_0^2$，于是 $a=A_0/s$、$b=1/(w_0^2s)$。这些值在所给函数形式内是唯一的。对任意实数 $z$，$s(z)$ 的实部是 $1$，所得公式无奇点；代回 $u$ 正是命题 4.3 已验证的全实轴解。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 由 (4.5)，固定 $z$ 时，写 $w=w(z)$，有
$$
I(r,z)=\frac{|A_0|^2w_0^2}{w^2}e^{-2r^2/w^2}.
$$
在极坐标中，角向积分给出 $2\pi$，径向面积因子为 $r\,dr$。令 $\xi=2r^2/w^2$，则 $r\,dr=(w^2/4)\,d\xi$，所以
$$
\int_{\mathbb R^2} I\,dx\,dy
=\frac{2\pi|A_0|^2w_0^2}{w^2}\frac{w^2}{4}
  \int_0^\infty e^{-\xi}\,d\xi
=\frac{\pi}{2}|A_0|^2w_0^2.
$$
它不随 $z$ 改变：峰值下降的因子 $1/w^2$ 被积分中的面积因子 $w^2$ 抵消。对 $r\le\alpha w$，只需把积分上限改为 $2\alpha^2$，因此所求比例为 $1-e^{-2\alpha^2}$。特别地，$r\le w$ 的圆盘包含约 $86.5\%$ 的积分强度，而边沿的局部强度为轴上强度的 $e^{-2}$ 倍，约 $13.5\%$。前者是面积积分之比，后者是两点的强度之比。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 由命题 4.5 的宽度公式和 $kw_0^2=2z_R$，
$$
B:=\frac{2}{kw_*^2}=\frac{z_R}{z^2+z_R^2}>0.
$$
同一命题给出 $\kappa_*=z/(z^2+z_R^2)$。两式平方相加，令 $D=\kappa_*^2+B^2$，便有 $D=1/(z^2+z_R^2)$。因此任何符合观测的解都必须满足
$$
z=\frac{\kappa_*}{D},\qquad z_R=\frac{B}{D},\qquad
w_0=\sqrt{\frac{2B}{kD}}.
$$
反过来，按这些式子定义的 $z_R>0$、$w_0>0$ 满足 $kw_0^2=2z_R$，且 $z^2+z_R^2=1/D$。代回宽度和曲率公式，得到的确是 $w_*$ 与 $\kappa_*$，所以这组解存在且唯一。若 $\kappa_*=0$，公式给出 $z=0$、$w_0=w_*$，所测截面就是束腰。

若只知道 $w_*$，则任取 $0<w_0\le w_*$，令 $z_R=kw_0^2/2$ 和 $z=z_R\sqrt{(w_*/w_0)^2-1}$，都能得到同样的测量半径。单独的宽度没有区分较细但已经展开的束，与恰在束腰的较宽的束。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 由 (4.1) 和命题 4.3，$E=e^{ikz}u_{zz}$。记 $\rho=r^2/w_0^2$，对固定的 $x,y$，$\rho$ 不随 $z$ 变。用命题 4.3 证明中的一阶导数式、$s'=i/z_R$ 和乘积法则，得到
$$
u_z=\frac{i}{z_R}\left(-\frac1s+\frac{\rho}{s^2}\right)u,\qquad
u_{zz}=-\frac{1}{z_R^2}
\left(\frac2{s^2}-\frac{4\rho}{s^3}+\frac{\rho^2}{s^4}\right)u.
$$
依 (4.5)，$w(z)=w_0|s|$，故在指定区域内 $\rho\le c^2|s|^2$，而 $|s|\ge1$。括号中三项的模依次不超过 $2$、$4c^2$、$c^4$。因为 $A_0\ne0$，式 (4.4) 处处非零，且 $|U|=|u|$，所以
$$
\frac{|E|}{|U|/w_0^2}
\le (2+4c^2+c^4)\frac{w_0^2}{z_R^2}
=\frac{4(2+4c^2+c^4)}{(kw_0)^2}.
$$
在 $z=0,\ r=w_0$ 处，$s=1$、$\rho=1$，上面的导数式给出 $u_z=0$，却有 $u_{zz}=u/z_R^2\ne0$。所以这里不能以 $|2ik u_z|$ 归一化。即使只沿腰面从 $r<w_0$ 逼近该圆周，分母也趋于零、分子却趋于非零值，仍不存在统一上界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 平面界面对约化斜率是恒等，玻璃内传播长度的约化值是 $15/(3/2)=10\,\mathrm{mm}$。因此约化状态下的矩阵是
$$
M_q=\begin{pmatrix}1&10\\0&1\end{pmatrix},
$$
这里用毫米表示高度。输入 $q=1\cdot0.01=0.01$，出射参考面的 $q$ 仍为 $0.01$，高度为 $0.2+10\cdot0.01=0.3\,\mathrm{mm}$，裸斜率为 $0.01/(3/2)=1/150$。改用裸斜率，$M_p=\operatorname{diag}(1,2/3)M_q=\begin{pmatrix}1&10\\0&2/3\end{pmatrix}$，也给出同一结果。$\det M_q=1$，$\det M_p=2/3$；折射率的因子没有消失，而是被约化坐标吸收了。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 第一矩阵的行列式为 $1/2+10/20=1$。空气折射率取 $1$，且 $B=-10\,\mathrm{mm},D=1/2$，故由（5.3）求出像面在输出面右侧 $20\,\mathrm{mm}$，放大率 $2$。确实，左乘 $\mathsf P(20)$ 后首行变为 $(2,0)$。第二矩阵也有行列式 $1$，其中 $D=0$、$B=-6\,\mathrm{mm}\ne0$；输出面延长后这一项不变，因此给定输入面没有有限共轭像面。但是 $C=(1/6)\,\mathrm{mm}^{-1}\ne0$，轴向平行入射的焦点在离输出面 $-A/C=-12\,\mathrm{mm}$ 的位置，只是出射光线向后延长的虚焦点。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 以毫米为单位，$t=30/(3/2)=20$，$\varphi_1=1/100,\varphi_2=1/200$，由（5.4）得
$$
M=\begin{pmatrix}4/5&20\\-7/500&9/10\end{pmatrix}.
$$
等效焦距是 $500/7\,\mathrm{mm}$，后焦距是 $-A/C=400/7\,\mathrm{mm}$。式（5.5）给 $a_*=(9/10-1)/(-7/500)=50/7\,\mathrm{mm}$，$b_*=(4/5-1)/(-7/500)=100/7\,\mathrm{mm}$，后二者在空气中数值就是等效传播距离。厚度归零时 $t=0,A=D=1,C=-(1/100+1/200)=-3/200$，两种焦距都为 $200/3\,\mathrm{mm}$。在这组参数中，厚度使逆光焦度增大，后焦距却缩短，因为输出参考面的移位也参与了计算。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 以毫米为单位，从第一片之前到第二片之后的矩阵为
$$
M=\mathsf L(1/80)\mathsf P(120)\mathsf L(1/40)
=\begin{pmatrix}-2&120\\0&-1/2\end{pmatrix}.
$$
因为 $C=0$，相同的入射斜率给出相同的出射斜率，系统把平行束映为平行束；对于轴向平行束，两射线高度差缩放为原来的 $-2$ 倍。改用第一片前 $40\,\mathrm{mm}$ 和第二片后 $80\,\mathrm{mm}$ 两平面，矩阵改为
$$
\mathsf P(80)M\mathsf P(40)=
\begin{pmatrix}-2&0\\0&-1/2\end{pmatrix}.
$$
此时 $B=0$，两平面成像，横向放大率是 $-2$，说明像倒立且高度绝对值放大两倍。区分所选参考平面后，“内部系统无焦”和“这对外部平面成像”并不矛盾。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 同一物点发出的两条射线在输入面高度差为零，约化斜率差为 $n_{\mathrm{in}}\Delta p$。任意线性传输 $M$ 把差向量也按同一矩阵变换。因 $B=0$，输出高度差仍为零，约化斜率差为 $D n_{\mathrm{in}}\Delta p$。由 $\det M=1$ 得 $D=1/m$；最后除以 $n_{\mathrm{out}}$ 还原裸斜率差，正得 $n_{\mathrm{in}}\Delta p/(n_{\mathrm{out}}m)$。代入给定数值，比例为 $-1/3$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 记 $\widetilde g(\boldsymbol x)=e^{2\pi i\boldsymbol\nu_0\cdot\boldsymbol x}g(\boldsymbol x)$。其变换为 $\widehat g(\boldsymbol\nu-\boldsymbol\nu_0)$。在逆变换中令 $\boldsymbol\eta=\boldsymbol\nu-\boldsymbol\nu_0$，展开
$|\boldsymbol\eta+\boldsymbol\nu_0|^2=|\boldsymbol\eta|^2+2\boldsymbol\eta\cdot\boldsymbol\nu_0+|\boldsymbol\nu_0|^2$，可将混合项 $e^{-2\pi i\lambda z\boldsymbol\eta\cdot\boldsymbol\nu_0}$ 合到逆 Fourier 的指数，得到
$$
(\mathcal U_z\widetilde g)(\boldsymbol x)
=e^{2\pi i\boldsymbol\nu_0\cdot\boldsymbol x-i\pi\lambda z|\boldsymbol\nu_0|^2}
(\mathcal U_zg)(\boldsymbol x-\lambda z\boldsymbol\nu_0).
$$
可先对 Schwartz 函数计算，再由两边算子在 $L^2$ 上连续推广。新增的乘子模为一，故强度图只沿 $\lambda z\boldsymbol\nu_0$ 方向平移。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 理想焦面用（6.5），将 $\nu_x=x/(\lambda F),\nu_y=y/(\lambda F)$ 代入矩形孔径的（6.4）。因此第一暗纹距离分别为
$$
\frac{\lambda F}{L_x}=27.5\,\mu\mathrm m,\qquad
\frac{\lambda F}{L_y}=55\,\mu\mathrm m .
$$
沿轴两侧都有一个对称的暗纹，所以中心亮斑宽度分别为 $55\,\mu\mathrm m$ 和 $110\,\mu\mathrm m$。横向孔径是竖向的两倍，焦面横向中心斑宽度是竖向的一半。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 圆盘的 $\|g\|_1=\pi a^2$，而
$$
\int |\boldsymbol\rho|^2 g(\boldsymbol\rho)\,d\boldsymbol\rho
=2\pi\int_0^a r^3\,dr=\frac{\pi a^4}2 .
$$
由（6.3）可使绝对误差至多为 $\|g\|_1$ 的 $\pi a^2/(2\lambda z)$ 倍。因此 $z\ge50\pi a^2/\lambda$ 是充分条件。这个分母是整个孔径的 $\|g\|_1$，不等于每个频率的 $|\widehat g(\boldsymbol\nu)|$。在暗纹及其附近，后者可为零或极小，相对误差可能无定义或比百分之一大得多。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 由二维 Gaussian 公式，$\widehat g(\boldsymbol\nu)=\sigma^2 e^{-\pi\sigma^2|\boldsymbol\nu|^2}$。乘（6.1）的传播相位，再用同一 Gaussian 公式逆变换，得
$$
(\mathcal U_zg)(\boldsymbol x)=
\frac{\sigma^2}{\sigma^2+i\lambda z}
\exp\left[-\frac{\pi|\boldsymbol x|^2}{\sigma^2+i\lambda z}\right].
$$
在初始面应有 $g=e^{-r^2/w_0^2}$，所以 $w_0=\sigma/\sqrt\pi$。将分母写成 $\sigma^2(1+iz/z_R)$，得 $z_R=\sigma^2/\lambda=\pi w_0^2/\lambda=kw_0^2/2$。这正是第四章直接代入傍轴方程求出的包络。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 设 $P$ 是中心在原点的单孔振幅。两个位移分别引入 $e^{i\pi b\nu_x}$ 与 $e^{-i\pi b\nu_x}$，故变换为 $2\cos(\pi b\nu_x)\widehat P(\nu_x,\nu_y)$。在 $\nu_y=0$ 的轴上，第一正的干涉零点为 $\nu_x=1/(2b)$，对应自由传播远场模型中的 $x=\lambda z/(2b)$。因 $b>L_x$，有 $0<L_x/(2b)<1$，故单孔因子 $\operatorname{sinc}(L_x/(2b))$ 不为零。换一个孔的相位为 $\pi$，相加改为相减，变换多出的因子换成 $\pm2i\sin(\pi b\nu_x)$（符号取决于改哪一个孔）。中心因子为零，原来的相长中心变成相消暗点。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 对频率 $(1/2,1/4)$，两个因子分别为 $1-(1/2)/2=3/4$、$1-1/4=3/4$，所以 $H=9/16$，反差倍率也是 $9/16$。对 $(1/2,1)$，第一因子仍是 $3/4$，第二因子为零，故 $H=0$、反差倍率为零。矩形孔径的重叠要求两个坐标方向的移位都未达到对应的宽度；斜条纹虽在第一方向变化慢，第二方向若变化过快也不能留下调制。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 平移瞳函数在其 Fourier 变换上乘 $e^{-2\pi i\boldsymbol\xi\cdot\boldsymbol\rho_0}$。这个因子的模等于一，且瞳函数范数不变，所以 $p_1=p$、$H_1=H$。对 $P_2$ 则有 $\widehat P_2(\boldsymbol\xi)=\widehat P(\boldsymbol\xi-\boldsymbol\ell)$。于是 $h_2(\boldsymbol x)=h(\boldsymbol x-\Gamma\boldsymbol\ell)$，$p_2(\boldsymbol x)=p(\boldsymbol x-\Gamma\boldsymbol\ell)$，故
$$
H_2(\boldsymbol\nu)=e^{-2\pi i\Gamma\boldsymbol\nu\cdot\boldsymbol\ell}H(\boldsymbol\nu).
$$
也可直接用相关式核对：第一因子在 $\boldsymbol\rho$ 上得到正的相位，第二因子在 $\boldsymbol\rho+\Gamma\boldsymbol\nu$ 上共轭后得到负的相位；相减只剩 $-2\pi\Gamma\boldsymbol\nu\cdot\boldsymbol\ell$。两种操作都不改变 MTF，但第二种会平移点像。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 用 $H$ 乘正频率的复条纹系数再取实部，得
$$
(p*I)(\boldsymbol x)=I_0\left[1+\frac14\cos(2\pi\boldsymbol\nu\cdot\boldsymbol x+\pi/4)\right].
$$
平均仍为 $I_0$，相对调制从 $3/4$ 变成 $1/4$。若沿单位方向 $\boldsymbol n=\boldsymbol\nu/|\boldsymbol\nu|$ 读峰值位置，相位加 $\pi/4$ 后，为回到同一峰值需将沿 $\boldsymbol n$ 的坐标向负方向移 $1/(8|\boldsymbol\nu|)$。重复条纹不能区别再平移整数个周期，所以位移只在模 $1/|\boldsymbol\nu|$ 的意义下确定。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 记左窗面积为 $A_w$，其中心的横坐标比右窗小 $d$。在相关式中考察 $P(\boldsymbol\rho)\overline{P(\boldsymbol\rho+(d,0))}$。只要 $\boldsymbol\rho$ 位于左窗，它平移后正好位于右窗；位于右窗时平移后不在任一窗。因两窗分离，不发生同窗的其它交叠。因此积分在异号情形为 $-A_w$，范数平方是 $2A_w$，所以 $H=-1/2$、MTF 为 $1/2$。两窗同号时积分为 $A_w$，得到 $H=1/2$，MTF 仍为 $1/2$。这两幅条纹的差别是相位反转，单看 MTF 分不出来。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 正弦积分在中心反演下变号，偶的 $p$ 使其积分为零，故 $H(\boldsymbol\nu)=\int p(\boldsymbol x)\cos(2\pi\boldsymbol\nu\cdot\boldsymbol x)\,d^2\boldsymbol x$ 是实数。将 $p\,d^2\boldsymbol x$ 当成概率测度，写 $C=\cos(2\pi\boldsymbol\nu\cdot\boldsymbol x)$，那么
$$
H(2\boldsymbol\nu)=2\mathbb E(C^2)-1\ \ge\ 2(\mathbb E C)^2-1=2H(\boldsymbol\nu)^2-1 ,
$$
其中不等式是方差非负。仅有逐点 $|H|\le1$ 不够。例如沿一条频率轴取 $C_\nu=\cos(2\pi\nu)$、$H=C_\nu+(1-C_\nu^2)/4$，由于 $c\mapsto c+(1-c^2)/4$ 在 $[-1,1]$ 严格递增且端值为 $\pm1$，这一偶的连续函数有界且 $H(0)=1$。但 $H(1/4)=1/4$、$H(1/2)=-1<2(1/4)^2-1$，不能来自这样的 PSF。这一不等式只是必要条件，不是完整的实现判据。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 圆孔光学截止为 $1/(\lambda N_F)=1/(2\,\mu\mathrm m)=0.5$ 周期每微米，轴向 Nyquist 频率同为 $1/(2\Delta_x)=0.5$ 周期每微米。第一暗环半径约 $1.22\lambda N_F=2.44\,\mu\mathrm m$。频率界相等时，(8.1) 中 $\eta=1$，两圆盘只相切、无重叠面积，故其光学调制已为零。不是因为 Nyquist 算式本身必然把该频率消掉；零来自圆孔。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 由 (8.1) 求导（或从面积积分对其下限求导），
$$
M'(\eta)=-\frac4\pi\sqrt{1-\eta^2}.
$$
代入 $\eta=1/2$ 得 $\frac2\pi(\pi/3-\sqrt3/4)=2/3-\sqrt3/(2\pi)$。再用 $M(1)=0$ 写
$$
M(\eta)=\frac4\pi\int_\eta^1\sqrt{1-s^2}\,ds.
$$
其中 $\sqrt{1-s^2}=\sqrt{1+s}\sqrt{1-s}$，而在 $s\in[\eta,1]$ 上，$\sqrt{1+s}$ 介于 $\sqrt{1+\eta}$ 和 $\sqrt2$。因此积分与 $\sqrt2\int_\eta^1\sqrt{1-s}\,ds$ 渐近相等；后者等于 $(2\sqrt2/3)(1-\eta)^{3/2}$，得到所述系数。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** $h(0)=\pi R^2/\Gamma$ 而 $\|P\|_2^2=\pi R^2$，故归一化峰值 $p(0)=\pi R^2/\Gamma^2$，半径翻倍使峰值变为四倍。第一暗环由 $2\pi Rr_1/\Gamma=j_{1,1}$ 决定，半径变为原来的一半；由差集直径得到的截止 $2R/\Gamma$ 则变为两倍。积分为一并不锁定峰值。事实上当 $R$ 翻倍，整个归一化 PSF 变成 $4p(2\boldsymbol x)$，二维积分的体元缩放恰抵去因子四；不是总能量突然增加。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 设 $f_1=2/(5\Delta_x)$、$f_2=3/(5\Delta_x)$。两种轴向光学传递因子由 (8.1) 都严格为正；像素因子 $\operatorname{sinc}(w f_i)$ 也为正，因为 $0<w f_i\le3/5<1$。设二者相乘为 $G_i>0$。令 $C_*=\tfrac12\min(G_1,G_2)$，给输入条纹 $i$ 的反差取 $C_i=C_*/G_i$，这两个数都在 $(0,1/2]$。光学与像素平均后，连续信号的同一平均亮度不变，两个条纹的反差都变为 $C_*$，仍只是频率不同。对整数 $k$，有
$$
\cos(2\pi f_2 k\Delta_x)=\cos\bigl(2\pi k-2\pi f_1 k\Delta_x\bigr)
=\cos(2\pi f_1 k\Delta_x).
$$
两个条纹都只沿横向变化，所以所有二维像素样本相同。这里并未假设两种频率的连续传递量相等，而是先用适当反差抵消两种滤波强度的差。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 两个向量的模都是 $1/\Delta_x$，又在光学截止内，所以圆孔的光学传递量正且相同。像素平方平均的乘子在第一条纹上是 $\operatorname{sinc}(1)\operatorname{sinc}(0)=0$，把它完全消掉；在第二条纹上是 $\operatorname{sinc}(1/\sqrt2)^2>0$，还保留一部分反差。原因是平方形感光区沿两个坐标轴分别平均，不像圆孔那样在平面旋转下不变。这里比较的是取样前的滤波，而不宣称两个频率都能从离散格点无混叠地恢复。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 法向入射下两类偏振导纳相同，$Y_j=k_j/(\mu\omega)$，所以 $Y_2=2Y_1$。式（9.3） 给出 $r=-1/3,\ t=2/3$；入射、反射同处媒质 $1$，故 $\mathcal R=1/9$，而 $\mathcal T=2(2/3)^2=8/9$。界面上 $1+r=2/3=t$，且上游总切向磁场变量是 $Y_1(1-r)=4Y_1/3$，下游是 $Y_2t=4Y_1/3$。两个连续条件逐一满足。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 此时 $Y_1^s=3,Y_2^s=8,Y_1^p=25/3,Y_2^p=10$。代入 $t=2Y_1/(Y_1+Y_2)$ 得 $t_s=6/11,\ t_p=10/11$。于是
$$
\mathcal T_s=\frac83\frac{36}{121}=\frac{96}{121},\qquad
\mathcal T_p=\frac65\frac{100}{121}=\frac{120}{121}.
$$
切向电场的平方模比为 $36/121$ 和 $100/121$，但每侧同样大小的切向电场所带法向功率正比于该侧导纳；因此不能直接比较电场平方模。也可用 $\mathcal R+\mathcal T=1$ 核对，因为 $r_s=-5/11,\ r_p=-1/11$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** $k_2/k_1=\sqrt{\mu_2\varepsilon_2/(\mu_1\varepsilon_1)}=4$。但法向导纳 $Y_j=\sqrt{\varepsilon_j/\mu_j}$ 完全相等，因此 $r=0,t=1$，全部法向平均功率透射。波数决定相位怎样沿传播方向积累，界面反射则取决于是否能同时匹配切向电场和磁场；改变前者不一定破坏后者。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 写 $A=A_+e^{iqz}+A_-e^{-iqz}$、$G=Y(A_+e^{iqz}-A_-e^{-iqz})$。令 $C=A_+\overline{A_-}e^{2iqz}$，则
$$
A\overline G=Y\bigl(|A_+|^2-|A_-|^2-C+\overline C\bigr).
$$
交叉项纯虚，所以平均功率 $\tfrac12\Re(A\overline G)=\tfrac Y2(|A_+|^2-|A_-|^2)$ 不随位置变。反过来，$|A|^2=|A_+|^2+|A_-|^2+2\Re C$；例如 $A_+=A_-=1$ 时，法向功率恒为零，电场平方模却为 $4\cos^2(qz)$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 把从 $2$ 入射的切向电场取为 $1$，则该侧的总 $G$ 为 $-Y_2+Y_2r_{21}$，媒质 $1$ 侧的 $G$ 为 $-Y_1t_{21}$。连续条件化成 $1+r_{21}=t_{21}$、$Y_2(1-r_{21})=Y_1t_{21}$，给出
$$
r_{21}=\frac{Y_2-Y_1}{Y_1+Y_2}=-r_{12},\qquad
t_{21}=\frac{2Y_2}{Y_1+Y_2}.
$$
从两个方向传输时，乘各自的出入导纳之比的平方根，均得 $2\sqrt{Y_1Y_2}/(Y_1+Y_2)$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**10.1** 折射率之比为 $k_2/k_1=2$，故 $\theta_{\rm B}=\arctan 2$，互余的透射角是 $\arctan(1/2)$。Brewster 条件 $\varepsilon_1 q_2=\varepsilon_2 q_1$ 给出 $q_2/q_1=4$。对 $s$ 偏振则导纳之比就是 $q_2/q_1$，所以 $r_s=(1-4)/(1+4)=-3/5$，$\mathcal R_s=9/25$。消掉 $p$ 的反射并未消掉 $s$ 的反射。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**10.2** $q_1=\sqrt{25-16}=3,\ \chi=\sqrt{16-9}=\sqrt 7$。因为 $\mu\omega=1$，有 $\varepsilon_j\omega=k_j^2$。代入导纳，
$$
r_s=\frac{3-i\sqrt 7}{3+i\sqrt 7},\qquad
r_p=\frac{25/3+i9/\sqrt 7}{25/3-i9/\sqrt 7}.
$$
每个式子的分子与分母共轭，所以模为一。以主辐角在 $(-\pi,\pi]$ 为约定，从 $x>0$ 得 $\arg[(x-iy)/(x+iy)]=-2\arctan(y/x)$；因此 $s$ 的主辐角为负，$p$ 的主辐角为正。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**10.3** 令 $Y_{1,c}^p=\varepsilon_1\omega/\sqrt{k_1^2-k_2^2}$，严格为正且有限；$s$ 的入射导纳也有有限正极限。因 $q_2=i\chi\to0$，$Y_2^s\to0$ 而 $|Y_2^p|\to\infty$，故 $r_s\to1,\ r_p\to-1$。$p$ 的电场满足 $E_z=-\kappa t_p/q_2$（取 $z=0$，去掉公共切向相位）。把 $t_p$ 改写成
$$
t_p=\frac{2q_2Y_1^p}{q_2Y_1^p+\varepsilon_2\omega}
$$
即知 $E_z\to-2k_2Y_{1,c}^p/(\varepsilon_2\omega)\ne0$。趋零的是切向 $E_x=t_p$，不是整个透射电场矢量。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**10.4** 振幅相对值是 $e^{-\chi z}$，半振幅深度为 $(\log 2)/\chi$。沿面平均功率相对值是 $e^{-2\chi z}$，半功率深度为 $(\log 2)/(2\chi)$。法向平均功率在任何深度都是零，因为 $G=i\chi A/(\mu_2\omega)$，从而 $A\overline G$ 纯虚；这与沿面功率可以为正并不矛盾。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**10.5** 写 $a=\varepsilon_2/\varepsilon_1\in(0,1)$。由 $\tan^2\theta_{\rm B}=a$ 得 $\sin^2\theta_{\rm B}=a/(1+a)$，由临界条件 $k_1\sin\theta_{\rm c}=k_2$ 得 $\sin^2\theta_{\rm c}=a$。因 $0<a/(1+a)<a$，而 $\sin^2$ 在 $(0,\pi/2)$ 上严格递增，所求严格不等式成立。若 $a=1/4$，两角分别为 $\arctan(1/2)$ 和 $\arcsin(1/2)=\pi/6$。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** $n_1=n_0$ 给 $r_0=\rho=0$，所以 $t_{\mathrm p}=e^{i\delta}$、$r_{\mathrm p}=0$。模平方分别为一和零，但两面间仍有光程，出射场相对于入射面的相位可以改变 $\delta$。若只测能量，不会读出模为一的相因子；用别的光路作参照则可测相差。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** $r_0=-1/2$，$\rho=1/4$，使 $F=4(1/4)/(3/4)^2=16/9$。峰值是一，谷值为 $1/(1+16/9)=9/25$，平均 $(1-\rho)/(1+\rho)=3/5$。因为 $F>1$，半高宽与峰间距的比是 $(2/\pi)\arcsin(3/4)$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** $F\ge1$ 等价于 $4\rho\ge(1-\rho)^2$，也就是 $\rho^2-6\rho+1\le0$。两个根是 $3-2\sqrt2$ 与 $3+2\sqrt2$；只考虑 $0\le\rho<1$，下界为 $3-2\sqrt2$。对 $n_1=3/2$，$r_0=-1/5,\rho=1/25$，于是 $F=(4/25)/(24/25)^2=25/144<1$，不存在绝对半高宽。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 首次脉冲透过两面的功率是 $(1-\rho)^2$，每额外往返两次反射把功率乘 $\rho^2$。脉冲互不重叠，所以积分总功率为 $(1-\rho)^2/(1-\rho^2)=(1-\rho)/(1+\rho)$。只乘两面透过率漏掉了后续全部脉冲，除 $\rho=0$ 外严格偏低。此处不靠每个频率的相消，而是按不重叠的出射脉冲加能量。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 记保留和为 $t_M$。剩余振幅模不超过 $(1-\rho)\sum_{m>M}\rho^m=\rho^{M+1}$，而 $|t_M|\le1-\rho^{M+1}$、$|t_{\mathrm p}|\le1$。于是
$$
\bigl||t_{\mathrm p}|^2-|t_M|^2\bigr|
\le(|t_{\mathrm p}|+|t_M|)|t_{\mathrm p}-t_M|
\le(2-\rho^{M+1})\rho^{M+1}.
$$
在 $\delta$ 为 $\pi$ 的整数倍时各项方向相同，$|t_{\mathrm p}|=1$、$|t_M|=1-\rho^{M+1}$，两个不等式同时取等。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 裸界面振幅为 $(1-9/4)/(1+9/4)=-5/13$，反射率 $25/169$。匹配层要 $n_1=\sqrt{9/4}=3/2$、$L=\lambda_0/(4n_1)=\lambda_0/6$。这给 $a=b=-1/5$，且 $e^{2i\delta}=-1$，所以两项在 (12.1) 的分子中抵消，分母仍为 $1-1/25>0$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 由 (12.3)，振幅为 $(9/4-4)/(9/4+4)=-7/25$，故 $R=49/625$，小于裸界面 $25/169$，但不是零。相位达到相消所需的反向，而两个分量幅度不同，仍有剩余。从裸界面降到这里可以改善成像，不能把这个效果与完全匹配混为一谈。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 最薄匹配层在 $\nu_0$ 有 $\delta=\pi/2$，无色散时在 $2\nu_0$ 则 $\delta=\pi$，所以 $e^{2i\delta}=1$。将 Fresnel 分式代入 $(a+b)/(1+ab)$，分子、分母各有同因子 $2n_1$，商为 $(n_0-n_2)/(n_0+n_2)$，正是裸界面振幅。小频偏给 $\epsilon=(\pi/2)h$，(12.2) 于是给 $R=\pi^2a^2 h^2/(1-a^2)^2+O(h^4)$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 此时 $b=-a$，故分子为 $a(1-e^{2i\delta})$。若 $n_1=n_0$，则 $a=0$，任何厚度相位均无反射；若 $n_1\ne n_0$，则须 $e^{2i\delta}=1$，即 $\delta=m\pi$，不是四分之一波。原定理用 $n_0\ne n_2$ 排除了 $a=-b$ 的相消分支，换假设后正是这个分支在起作用。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 反向两界面振幅为 $-b,-a$，同一薄膜的 $\delta$ 不变。分母依然是 $1+ab e^{2i\delta}$；原正、反两个分子的模平方均是 $a^2+b^2+2ab\cos(2\delta)$。所以反射功率相同。取 $n_0\ne n_2$、$\delta=\pi$，正向振幅为 $(a+b)/(1+ab)\ne0$，反向为其相反数；它们功率相同而振幅不同。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 膜料折射率记为 $n_1$。其四分之一波矩阵使 $(1,n_s)^\mathsf T$ 变成 $(-in_s/n_1,-in_1)^\mathsf T$，故入口导纳 $Y=n_1^2/n_s$。令 $Y=n_0$ 才无反射，而这就是 $n_1^2=n_0n_s$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** $\eta^{2N}=(3/2)^8=6561/256$，所以 $r_{\rm HL}=(256-6561)/(256+6561)=-6305/6817$，反序的 $r_{\rm LH}=6305/6817$。两者功率反射率相同，均为 $(6305/6817)^2$。相同的反射功率并不意味着相同的反射相位。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 相同外介质的反射率是 $[(4^N-1)/(4^N+1)]^2$，随非负整数 $N$ 递增。取 $N=2$ 得 $(15/17)^2=225/289<0.9$；取 $N=3$ 得 $(63/65)^2=3969/4225>0.9$，故最少三对。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 有限层数下 $a,b$ 都有限，且 $n_0a+b\ne0$；由 $t=2n_0/(n_0a+b)$ 及 $n_0>0$，$t$ 不为零。等价地，若右侧无入射且无透射，两种切向场都为零；通过有限多个可逆矩阵回传，入口两场也零，不可能有单位入射。多层极限的分母可以无限增长，尽管每个有限堆叠分母均有限；所以与趋零完全不矛盾。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 在无色散模型，每层相位与频率成正比，故此时各层相位为 $\pi$，传输矩阵都是 $-I$。每一对矩阵乘积为 $I$，所以入口看见的导纳就是 $n_s$；反射振幅等于裸界面的 $(n_0-n_s)/(n_0+n_s)$。中心频率的对角乘积以 $\delta=\pi/2$ 为前提，而新的矩阵虽也是对角的，却没有任何导纳倍率。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 令 $\theta=\arcsin(1/3)$，端点频率是 $\nu_\pm=\nu_0(1\pm2\theta/\pi)$，相对频宽为 $4\theta/\pi$。对应波长为 $\lambda_\pm=c/\nu_\pm$，平均值为 $\lambda_0/[1-(2\theta/\pi)^2]$，不等于 $\lambda_0=c/\nu_0$，所以关于波长不对称；频率端点的顺序也在取倒数后颠倒。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 中心频率的矩阵为 $-\operatorname{diag}(\eta^{-1},\eta)$，所以增长根为 $-\eta$，模是 $\eta$。当 $n_0=n_s$，
$$
\mathcal T_N=1-R=\frac{4\eta^{2N}}{(1+\eta^{2N})^2}
\sim4\eta^{-2N}.
$$
指数与定理 14.2 相同，这个匹配外介质的特例还给出常数 $4$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** $\det M=1$ 且 $\operatorname{tr}M=0$，所以 $M^2=-I$。因此 $M^{2k}=(-1)^kI$，对应裸界面功率透射；$M^{2k+1}=(-1)^k M$，对应单对的透射，因为共同的符号不改变分母的模。如果这两种值不相等，透射率就随奇偶往复变化，不可能随着层数单调下降。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 直接乘矩阵给
$$
\tau=\cos\delta_{\rm H}\cos\delta_{\rm L}
-\frac{\eta+\eta^{-1}}2\sin\delta_{\rm H}\sin\delta_{\rm L}.
$$
若两相位和为 $\pi$，余弦相反而正弦相同，于是 $\tau=-1-(\tfrac12(\eta+\eta^{-1})-1)\sin^2\delta_{\rm H}$。折射率有反差使括号严格正，而给定区间使正弦平方严格正，所以 $\tau<-1$。四分之一波是两相位相等的特例，不是进入禁带的必要条件。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 用命题 14.3 得 $LM^Nw=(-1)^N(Lw-NLDw)$ 且 $LDw\ne0$，故
$$
\lim_{N\to\infty} N^2\mathcal T_N=\frac{4 n_0n_s}{|LDw|^2}.
$$
若没有折射率反差，设两层同折射率 $n$，两张矩阵相乘等于同一个介质中相位相加的传输矩阵；当总相位为 $\pi$ 时 $M=-I$，所以 $D=0$。这时尽管特征根重合，分母的模不随层数变化，因而没有 $N^{-2}$ 的衰减。这说明带边的非平凡 Jordan 项是必要原因。

</div>


## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 此时 $\eta=2$，所以 $\zeta=2^{4}=16$。当 $\phi=0$，全堆叠矩阵是 $I$，故 $\mathcal T=1$、$R=0$。当 $\phi=\pi/2$，由（15.1）
$$
\mathcal T=\frac{4}{(16+1/16)^2}=\frac{1024}{66049},
\qquad R=1-\mathcal T=\frac{65025}{66049}.
$$
改变的是缺陷的相位条件，不是两面镜各自在外观上变成了另一种材料。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 在中心相位，总矩阵去掉公共正负号后仍为 $\operatorname{diag}(a,a^{-1})$，$a=\eta^{N_{\rm R}-N_{\rm L}}$。右侧出射向量 $(1,n_s)^{\mathsf T}$ 因而在入口产生导纳 $Y=n_s/a^2$。反射系数为零等价于 $Y=n_0$，也就是
$$
\frac{n_s}{n_0}=a^2=\eta^{2(N_{\rm R}-N_{\rm L})}.
$$
能流守恒保证零反射就是功率全透，即使两端的电场振幅不相同。给定左边多一对和 $\eta=2$，所需比值为 $2^{-2}=1/4$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 交换层序后，从缺陷向左用 $\mathrm{LH}$ 的右到左矩阵，磁轴有倍率 $-\eta^{-1}$；从缺陷向右用 $\mathrm{HL}$ 矩阵的逆，磁轴也有倍率 $-\eta^{-1}$。两侧衰减的方向改为磁轴。缺陷将 $(0,H)^{\mathsf T}$ 送到 $(-i H\sin\phi/n_{\rm d},H\cos\phi)^{\mathsf T}$，它在磁轴上仍恰好要求 $\sin\phi=0$。有限对称镜在该相位依旧全透；从右侧外介质回到缺陷右端时，现在电分量乘 $\eta^{-N}$ 而磁分量乘 $\eta^N$，故被增强的是归一化磁场，模为 $n_0\eta^N$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 在正文层序的衰减支上，向右每跨一对，电分量乘 $-\eta^{-1}$。所以第 $j$ 个界面的振幅模为 $\eta^{-j}$，从零开始的平方和为
$$
\sum_{j=0}^{\infty}\eta^{-2j}
=\frac{1}{1-\eta^{-2}}.
$$
同一个固定起始振幅下，$\eta$ 越靠近一，越需要走许多层对振幅才显著下降，平方和也发散至无穷。这是在等效界面上的离散读数；实际能量体积分还含每层厚度和层内部的场，不能把上述数值本身直接当成体积分。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 选 $n_{\rm d}=n_0\eta^{-2N}$，就有 $Q=n_0$，全积等于外介质中一段相位为 $\phi$ 的均匀传播矩阵。因其导纳正好匹配外介质，任何 $\phi$ 都没有反射。选择 $\nu\ne\nu_0$ 时，每张镜层矩阵也改变；两边镜在一般频率不再是互逆的对角倍率。由 $Q=n_0$ 得到的透射等价，不能越出推导时固定镜相位的条件。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 直接用 $K_0=M(n_{\rm d},\phi)$，得到
$$
G_0(h)=\frac{n_{\rm d}-n_0^2/n_{\rm d}}{2n_0}\sin(m\pi+2mh),
\quad
G_0'(0)=(-1)^m m\left(\frac{n_{\rm d}}{n_0}-\frac{n_0}{n_{\rm d}}\right).
$$
在（16.2）取 $N=0$ 时，括号里的两个镜项均为零，缺陷导数正给同一结果。若 $n_{\rm d}=n_0$，$G_0$ 恒为零，所有频率全透，没有降到绝对半高 $1/2$ 的点，也没有这个意义的半高宽。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 给定数据中 $\eta=2$，式（16.3）给 $\kappa=(1+2/(2-1))/1=3$。故
$$
\frac{\Delta\nu_{1/2}}{\nu_0}\sim\frac{4}{3\pi}\,4^{-N}.
$$
对相同材料和同一个缺陷，两边各增加一对将 $N$ 变成 $N+1$，因此相邻两个完整宽度的比值趋于 $1/4$。这个比例是高镜对数下的渐近读数，不是对任意小 $N$ 都成立的等式。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 若频扫中另调厚度使 $\phi$ 恒等于 $m\pi$，则缺陷矩阵的导数为零，（16.2）只留下镜项，其归一化的失配斜率常数为
$$
\kappa_{\rm mir}=\frac{n_{\rm H}n_{\rm L}}{n_0(n_{\rm H}-n_{\rm L})}.
$$
若保持镜矩阵在中心的对角值不变，则只剩缺陷项，相应常数为 $\kappa_{\rm def}=m n_{\rm d}/n_0$。固定各层厚度的真实频扫同时含两项，故 $\kappa=\kappa_{\rm mir}+\kappa_{\rm def}$，两项均严格正。对同一个大 $N$，拿其中任一项单独猜（16.5）都会把中心峰估得过宽。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 由（16.4），当 $x=1/\kappa$ 时极限为 $1/(1+1)=1/2$；当 $x=2/\kappa$ 时极限为 $1/(1+4)=1/5$。给定非零频偏相当于固定某个 $h\ne0$，它的缩放坐标却是 $x=\eta^{2N}h$，会离开任何有界区间。证明中的 Taylor 余量也只在那种收缩区间有足够小的界。所以不能用局部线形代替固定频偏处的整份镜层传输计算。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 代入 $x=\eta^{2N}h$ 后，左式成为 $\int_{-R}^R\mathcal T_N(\eta^{-2N}x)\,dx$。一致收敛允许将极限移入积分，得到
$$
\int_{-R}^R\frac{dx}{1+\kappa^2 x^2}
=\frac{2}{\kappa}\arctan(\kappa R).
$$
实际光频的窗口是 $\nu_0\pm(2\nu_0/\pi)R\eta^{-2N}$，积分变量满足 $d\nu=(2\nu_0/\pi)dh$，所以结果还需乘 $2\nu_0/\pi$。这里 $R$ 先固定，不从局部结论直接推出整个频谱的总透射面积。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

固定 Jones 向量给 $S_0=1+1/4=5/4$、$S_1=1-1/4=3/4$、$S_2=0$、$S_3=2\operatorname{Im}(i/2)=1$。偏振向量长度是 $\sqrt{9/16+1}=5/4$，故偏振度一，虽是椭圆而非线偏振，它仍完全偏振。两个圆分析器的强度由 (17.4) 得 $9/8$ 与 $1/8$，其和为总强度 $5/4$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

混合光的 $J$ 是对角矩阵，对角值为 $3/5,2/5$。确定场的 $J$ 有相同对角值，但两个非对角元是 $\sqrt6/5$；因此横、竖偏振片读不到这次差异。四十五度处，混合矩阵的读数为 $1/2$，确定场则为 $1/2+\sqrt6/5$。不同的是两分量的乘积统计，不是各自强度。由此也可算出两者偏振度分别为 $1/5$ 与一。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

入射的四元组为 $(1,0,1,0)$。相位延迟后 $E$ 成为 $(1,i)^{\mathsf T}/\sqrt2$，出射四元组为 $(1,0,0,1)$。故两个圆分析器分别读一和零，而任意线分析器都读 $1/2$。总强度仍是一，偏振度仍是一；相位片只把可在线角度扫描中看到的相干项移到了圆分析方向。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

两种相位平均给 $\mathbb E e^{i\phi}=\cos(\pi/3)=1/2$。相干矩阵的对角元各为 $1/2$，两个非对角元各为 $1/4$。得到 $S_0=1$、$\boldsymbol S=(0,1/2,0)$，故偏振度为 $1/2$。较小特征值为 $1/4$，最多可扣出的不偏振矩阵为 $(1/4)I$，其总强度为 $1/2$。每次单独的场都完全偏振，统计平均却可只部分偏振。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

$ I(a_\alpha)=1+\tfrac12(\cos2\alpha+\sin2\alpha)$。括号最大为 $\sqrt2$、最小为 $-\sqrt2$，故读数区间为 $[1-\sqrt2/2,1+\sqrt2/2]$，取 $\alpha=\pi/8$ 即达最大。偏振向量长度为 $\sqrt2$，不偏振部分总强度为 $2-\sqrt2$，不是最暗读数 $1-\sqrt2/2$；单个线分析器只通过不偏振强度的一半。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

取四顶点次序为 $(+++),(+--),(-+-),(--+)$，每个符号位的绝对值是 $1/\sqrt3$。前两个读数为 $1+1/(2\sqrt3)$，后两个为 $1-1/(2\sqrt3)$。于是总和为四，(18.2) 取一半给二。向量和中共有的一项因 $\sum n_j=0$ 消失，只剩 $\frac12\sum_j n_jn_j^{\mathsf T}e_1=\frac23e_1$，再乘 $3/2$ 还原偏振向量 $e_1$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

任何线分析器都令 $n_3=0$；正负四十五度增加的是对 $S_2$ 的相反读数，不是 $S_3$。把负四十五度替换成 $a_+$ 后，令各读数为 $I_H,I_V,I_D,I_C$，反演式为
$$
S_0=I_H+I_V,\qquad S_1=I_H-I_V,\qquad
S_2=2I_D-I_H-I_V,\qquad S_3=2I_C-I_H-I_V.
$$
横、竖先给总强度和它们的差，斜线与圆读数分别在扣除总强度以后给两个余下分量。四个分析向量此时仿射无关。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

第一分量的误差是 $e_H-e_V$，后两项是 $2e_D-e_H-e_V$ 和 $2e_C-e_H-e_V$。两种横竖误差分别抵消了第一行与后两行的协方差，但后两行共用同一份负的总强度误差。因此协方差为
$$
\sigma^2
\begin{pmatrix}
2&0&0\\0&6&2\\0&2&6
\end{pmatrix}.
$$
其特征值为 $2\sigma^2,4\sigma^2,8\sigma^2$，最大在后两坐标同向的误差组合上，显著大于四面体的 $3\sigma^2$。这说明满秩并没有保证每个方向都同样稳定。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

无约束结果在物理锥外，因为 $r=2>b=1$。由 (18.3) 的一元最优解，$t=(3b+r)/4=5/4$，$\boldsymbol s=(0,0,5/4)$。平方误差为 $(1/4)^2+\frac13(3/4)^2=1/4$。若总强度固定为一，只能将 $\boldsymbol s$ 截到 $(0,0,1)$，误差为 $1/3$。联合投影保留原始偏振方向，但把总强度稍提高，从而更好解释四个观测读数。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

$|a^\dagger b|^2=\operatorname{tr}(aa^\dagger bb^\dagger)$，将两个投影分别写成 $(I+\sum_j n_jL_j)/2$，用迹正交性便得 $(1+n_a\cdot n_b)/2$。不同四面体点内积为 $-1/3$，故两分析器的强度重叠是 $1/3$，不是零。给定的 $n$ 可取
$$
a_x=\sqrt{(1+1/\sqrt3)/2},\qquad
a_y=\frac{1+i}{2\sqrt3\,a_x}.
$$
两分量平方和为一，且 $2\overline a_x a_y=(1+i)/\sqrt3$、$|a_x|^2-|a_y|^2=1/\sqrt3$，从而确为所求分析状态。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

$A=5/8$、$B=3/8$。不偏振入射为 $(1,0,0,0)$，输出是 $(5/8,3/8,0,0)$，偏振度 $3/5$。若要 $S'_1=0$，取 $S_1=-B/A=-3/5$；这仍在物理锥中，且 $S'_2=S'_3=0$。此时 $S'_0=5/8-(3/8)(3/5)=2/5$，输出完全不偏振。两个例子都没有更换元件，改变的是入射的横竖强度比例。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

输出场为 $(1,i/2)^{\mathsf T}/\sqrt2$。由强度和相干项得到 $(S'_0,S'_1,S'_2,S'_3)=(5/8,3/8,0,1/2)$，故 $\|\boldsymbol S'\|=\sqrt{9/64+1/4}=5/8$，偏振度仍为一。相位调到圆分析通道后，横竖强度还不相等，所以输出不是圆偏振；它是完全的椭圆偏振。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

$\eta_1=\log2$、$\eta_2=-\frac12\log2$，相加为 $\frac12\log2$。实际幅值矩阵 $D_2D_1$ 的两个值为 $1/\sqrt2,1/2$，强度透过比分别为 $1/2,1/4$。不偏振输入在两轴各放一半强度，出射总强度是 $(1/2+1/4)/2=3/8$，Stokes 差强度是 $(1/2-1/4)/2=1/8$，偏振度为 $1/3$。只知道对数比例的和可以求偏振度，但若没有两个幅值的共同尺度，就不能求透过总强度。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

$J'=aa^\dagger Jaa^\dagger=(a^\dagger J a)\,aa^\dagger$，所以输出强度为该分析器的读数 $a^\dagger J a$，只要非零，就完全沿 $a$ 偏振。总强度为 $S_0$ 的不偏振光有 $J=S_0 I/2$，输出 $S_0/2$、偏振度一。若完全沿与 $a$ 垂直的方向入射，则 $a^\dagger J a=0$，输出全无，不能再为零强度定义归一化偏振度。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

透过率极值分别是两个奇异值的平方，故奇异值为 $0.9,0.3$。行列式因子 $|\det K|^2=0.81\cdot0.09=0.0729$。不偏振光经两条主轴后的差强度与总强度之比为 $(0.81-0.09)/(0.81+0.09)=0.8$；随后若有酉变换，只会转动这个偏振方向，不改偏振度。因此这些标量可由强度极值确定，绝对朝向则仍需要偏振测量。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

相位因子平均为 $(e^{i\pi/3}+e^{-i\pi/3})/2=1/2$，故 $(S'_2,S'_3)=(1/2,0)$，其余两项 $S'_0=2,S'_1=1$ 不变。偏振度为 $\sqrt{1+1/4}/2=\sqrt5/4$，低于入射偏振度 $\sqrt2/2$。没有被缩短的是沿相位主轴的 $S_1$，不是每个方向一起跌了一半。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

单位竖偏振有 $J=e_2e_2^\dagger$。两种 Jones 变换只在竖向场上给 $+1$ 或 $-1$ 的公共相位，所以各自的输出相干矩阵都等于 $J$，非相干平均也等于 $J$，保持单位强度。平均 Jones 矩阵为 $\operatorname{diag}(1,0)$，乘竖向输入会得到零。这个零是先平均振幅造成的相消，在给定的强度平均模型中不存在。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

按基 $e_1\otimes e_1,e_1\otimes e_2,e_2\otimes e_1,e_2\otimes e_2$，负方向是 $v=(0,1,-1,0)^{\mathsf T}/\sqrt2$。转置的块矩阵交换第二、第三个基向量而固定第一、第四个，故 $\mathcal C_\Phi v=-v$，二次型 $v^\dagger\mathcal C_\Phi v=-1$。这不是对某个输入相干矩阵单独取二次型；它同时把四个矩阵单位的响应组合起来，检验这些响应是否共同来自同一组振幅分支。单独对 $J\succeq0$ 作转置确实仍半正定。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

$t=1/2$ 时单位分支概率 $5/8$，其余各 $1/8$；$t=-1/3$ 时单位分支概率零，三个 $L_j$ 各 $1/3$。对 $t=-1/2$，$\|\boldsymbol S'\|=\|\boldsymbol S\|/2\le S_0$，单束光始终通过物理锥检查；但块矩阵在 $v$ 方向特征值 $(1+3t)/2=-1/4$。因此不可能按这样的非相干 Jones 分支实现，即使单独检查任一输入的输出都找不到负强度。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

以四面体向量 $n_j$ 写输入列 $S_{\rm in}^{(j)}=(1,n_j^{\mathsf T})^{\mathsf T}$，四列组成可逆矩阵 $U$。每份输出的四读数用 (18.2) 还原，组成输出列矩阵 $V$，则 Mueller 矩阵为 $VU^{-1}$。理想横偏振片先把第 $j$ 份输入变成总强度 $(1+n_{j1})/2$ 的横偏振；第 $i$ 个分析器再通过其中 $(1+n_{i1})/2$。所以
$$
I_{ij}=\frac{(1+n_{i1})(1+n_{j1})}{4},\qquad
M=\frac12
\begin{pmatrix}
1&1&0&0\\1&1&0&0\\0&0&0&0\\0&0&0&0
\end{pmatrix}.
$$
把 $M$ 作用在任一输入列后，前两项相同且正好是横分量强度，后两项为零，与直接算得的输出一致。

</div>

## 第二十一章

[返回第二十一章习题](21_lossless_jones_rotations_and_composed_waveplates.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 第一条轴的 Stokes 向量是 $(\cos(\pi/2),\sin(\pi/2),0)=e_2$，水平线偏振对应 $e_1$。正转 $\pi/2$ 后，式 (21.3) 只留下叉积，即 $e_2\times e_1=-e_3$。总强度仍为一，故输出四元组为 $(1,0,0,-1)$。按照 (17.4)，正、负圆分析器的强度分别为 $0,1$。如果把垂直轴的附加相位改成负 $\pi/2$，这两个读数才会交换；不能换一个符号约定而不动圆分析器的标签。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 顺序 $1$ 再 $2$，第一片的固定轴就是入射 $e_1$，所以不动；随后绕 $e_2$ 的正四分之一转送到 $-e_3$。顺序 $2$ 再 $1$，先到 $-e_3$，然后 $e_1\times(-e_3)=e_2$。两结果不同。对半角参数，$c_1=c_2=1/\sqrt2$，$b_1=e_1/\sqrt2,b_2=e_2/\sqrt2$。故两次合成的 $c$ 都是 $1/2$，而
$$
 b_{2,1}=(e_1+e_2-e_3)/2,\qquad b_{1,2}=(e_1+e_2+e_3)/2 .
$$
两个向量都长 $\sqrt3/2$，差别正来自叉积的符号；相同延迟量不意味着相同转轴。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 半波片给 $U_1=-iL_1,U_2=-iL_2$，故 $U_2U_1=-L_2L_1=iL_3$，而 $U_1U_2=-L_1L_2=-iL_3$。共轭作用中两个负号抵消，所以确为同一偏振球转动，等价于 $U(e_3,\pi)$。它将 $e_1,e_2$ 变成 $-e_1,-e_2$，保持 $e_3$。这就是叉积非零仍不能仅凭光强区分两个次序的情形。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 记对应转动为 $R,R'$。既然 $Re_1=R'e_1$、$Re_2=R'e_2$，又因为它们均保取向，
$$
 Re_3=(Re_1)\times(Re_2)=(R'e_1)\times(R'e_2)=R'e_3.
$$
它们在一组基底上相同，故 $R=R'$，由定理 21.2 得 Jones 矩阵要么相同要么差一个负号。但 $e_1,-e_1$ 只告知同一条轴向；例如单位矩阵与 $U(e_1,\pi/2)$ 都让这两束输入原样通过，却会对 $e_2$ 输出不同。测量两次的关键在于输入方向不能共线。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 两块半波片的等效圆轴转角是 $2\gamma$，而偏振球轴差 $\gamma=2(\alpha_2-\alpha_1)$。取第一块机械轴角 $\alpha_1=0$，第二块 $\alpha_2=\pi/8$，顺序即为所需；式 (21.4) 也给 $(c,b)=(-1/\sqrt2,-e_3/\sqrt2)$，与 $(1/\sqrt2,e_3/\sqrt2)$ 的作用一致。若单片是线波片，其偏振球轴位于赤道且固定其轴上的非零向量；绕 $e_3$ 正转 $\pi/2$ 的所有固定向量都在 $e_3$ 轴上，没有任何非零赤道固定向量。故不可能由这样的单片实现。

</div>

## 第二十二章

[返回第二十二章习题](22_polarization_triangle_and_pancharatnam_phase.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 三个内积依次为 $1/\sqrt2,(1-i)/2,1/\sqrt2$，所以 $B=(1-i)/4$，$\Gamma=-\pi/4$。三点为 $e_1,e_2,-e_3$，在以其和为方向的开半球内；其短弧围出球面八分之一，大小为 $4\pi/8=\pi/2$，方向由负的三重积判为负。面积的一半与所算相角一致。交换 $b,c$ 使三对强度和最终单臂透过率不变，$B$ 取共轭，相角反转。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 首、次、末因子分别乘 $e^{i(\beta-\alpha)},e^{i(\gamma-\beta)},e^{i(\alpha-\gamma)}$；三者乘积是 $1$，所以 $B$ 不改。给定的例子第一对正交，$a^\dagger b=0$，另外两个因子是 $1/\sqrt2$。零的复振幅不携带可定的角度；相应分析链的出射强度为零，和参考臂叠加时交叉项也为零，不能用任意一个“零相位”替它补出三边和。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 线态的复内积是实数 $\cos(\alpha-\beta)$。第一组的乘积是 $(\sqrt3/2)^2(1/2)=3/8$，相角为 $0$；第二组是 $(1/2)^2(-1/2)=-1/8$，相角为 $\pi$。两组在偏振球上都位于赤道，故式 (22.2) 的虚部确实为零。相角还要看实部的符号，不能从“虚部为零”推出零相角。第二组的赤道角为 $0,2\pi/3,4\pi/3$，三点之和为零，不可能被同一个开半球包含，故也没有违背小三角形公式的条件。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 由例 22.2，$B=(1+i)/4$。顺序 $b,c,a$ 的复场为 $(1-i)a/4$，顺序 $c,b,a$ 为 $(1+i)a/4$；单臂强度同为 $1/8$。与 $ia/2$ 同相干叠加后，两场分别成为 $(1+i)a/4$、$(1+3i)a/4$，强度为 $1/8$、$5/8$，因此可分辨。这不是偏振分析器让一个次序多透了光，而是参考相位让两个反向相角产生了不同干涉项。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 小圆上系数 $\sin^2(\theta_0/2)$ 恒定，故
$$
 \oint\omega=2\pi\sin^2(\theta_0/2)=\pi(1-\cos\theta_0).
$$
$\theta_0=\pi/3$ 时为 $\pi/2$。将圆等分成 $m$ 段，角增量 $\Delta=2\pi/m$。按本章的光滑 Jones 代表，相邻内积一律为 $1-p+p e^{i\Delta}$，其中 $p=\sin^2(\theta_0/2)$。当 $\Delta\to0$ 时，它是 $1+i p\Delta+O(\Delta^2)$；靠近 $1$ 的连续相角因此为 $p\Delta+O(\Delta^2)$。对足够密的划分，每条短大圆弧都在开半球内，它的积分就是这个相角。相加给 $m p\Delta+O(m\Delta^2)=2\pi p+O(1/m)$，恰趋于小圆积分，而不是把每边主值的跳变误积成额外相位。

</div>

## 第二十三章　圆环瞳孔的重叠几何与归一化反差差异

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

圆环透光面积为 $\pi(1^2-(1/2)^2)=3\pi/4$，满圆孔面积为 $\pi$，比例为 $3/4$。归一化函数在位移零处为一，因为被积平方的积分就是其归一化分母。截止位移由外径决定，等于二；虽然中央面积被遮掉，外圆之间在接近这个位移时仍能出现正重叠。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

满圆孔重叠面积为

$$
I_1(3/2)=2\arccos(3/4)-\frac34\sqrt{4-9/4}
=2\arccos(3/4)-\frac{3\sqrt7}8.
$$

故 $H_{\rm full}=(2\arccos(3/4)-3\sqrt7/8)/\pi>0$。此时 $d=R+a=3/2<2R$，交叉项及内盘项均为零，圆环归一化分母为满圆孔的 $3/4$，所以 $H_{\rm ann}/H_{\rm full}=4/3>1$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

满圆孔右导数为 $-2/\pi$；圆环的导数为 $-2/[\pi(1-1/3)]=-3/\pi$。斜率绝对值比为 $(3/\pi)/(2/\pi)=3/2$。两者都从零位移处的值一开始下降，圆环在充分小的非零位移上下降更快。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

$d=0,1$ 时小圆完全处于大圆内（$d=1$ 时内切），交面积均为 $\pi$；$d=3$ 时外切，交面积为零。$d=2$ 时公共弦横坐标

$$
c=\frac{2^2+2^2-1^2}{2\cdot2}=\frac74.
$$

从小圆中心沿左向到弦的有向距离为 $d-c=1/4$，交集面积为 $G_2(7/4)+G_1(1/4)$，其中 $G$ 按正文公式计算。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

逐点有 $0\le P_{\rm ann}(x)\le\mathbf1_{D_R}(x)$，因此两相移因子的乘积也不超过满圆孔乘积。积分给出

$$
\pi(R^2-a^2)H_{\rm ann}(d)\le\pi R^2 H_{\rm full}(d).
$$

在 $R+a\le d<2R$ 时两重叠实际上相同；只因归一化分母 $\pi(R^2-a^2)$ 更小，圆环的归一化 MTF 才更大。这说明归一化反差的提高并不等价于绝对透过或重叠量的增大，二者可同时成立。

</div>

## 第二十四章　光瞳相位差方差与小像差时的传递函数

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

位移 $\boldsymbol d=(d_1,d_2)$ 时，

$$
\varphi(x,y)-\varphi(x+d_1,y+d_2)=-b_1d_1-b_2d_2,
$$

与重叠位置无关。因此在重叠为正时

$$
H_\varepsilon/H_0=e^{-\mathrm i\varepsilon(b_1d_1+b_2d_2)}.
$$

模为一，MTF 完全不变，而相位因子一般不是一，会改变条纹相位。这正对应像面点响应的平移而非形状改变。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

均值为零，方差为 $a^2$。期望为

$$
\mathbb E e^{\mathrm i\varepsilon D}
=\tfrac12 e^{\mathrm i\varepsilon a}+\tfrac12e^{-\mathrm i\varepsilon a}
=\cos(\varepsilon a).
$$

精确 MTF 比值是 $|\cos(\varepsilon a)|$；在原点附近余弦为正，展开为 $1-\varepsilon^2 a^2/2+O(\varepsilon^4)$。例如取 $\varepsilon=\pi/(2a)$，比值为零；虽然重叠权仍为正，但两个复数贡献完全抵消。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

重叠宽度为 $L-d=1$，中心关于坐标 $x+d/2$ 对称。相位差 $D=-2(x+1/2)$ 均匀分布在 $[-1,1]$，其方差为 $1/3$。精确 MTF 比值

$$
|\operatorname{sinc}(\varepsilon\beta d(L-d))|
=|\sin\varepsilon/\varepsilon|,
$$

零点取一。在原点附近 sinc 为正，Taylor 展开为 $1-\varepsilon^2/6+O(\varepsilon^4)$，也正是方差公式给出的结果。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

整瞳的横向均匀变量 $x\in[-L/2,L/2]$，其二、四阶矩分别为 $L^2/12,L^4/80$。因此

$$
\mathbb E_\nu\varphi=\frac{\beta L^2}{12},\quad
\operatorname{Var}_\nu\varphi
=\beta^2\left(\frac{L^4}{80}-\frac{L^4}{144}\right)
=\frac{\beta^2L^4}{180}.
$$

中心强度比为 $1-\varepsilon^2\beta^2L^4/180+O(\varepsilon^4)$。这不是某固定非零位移下的重叠相位差方差；两者的平均区域不同。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

中心归一化复振幅为

$$
\frac34 e^{0}+\frac14e^{\mathrm i\pi}
=\frac34-\frac14=\frac12,
$$

所以中心强度比为 $1/4$。这个精确值依赖的是两个区域的振幅积分比 $3:1$。只有在振幅均匀或已有权重等价依据时，几何面积比才可以代替振幅积分比；否则单凭区域面积不能确定这一归一化中心强度。

</div>

## 第二十五章

[返回第二十五章习题](25_circular_pupil_defocus_and_cutoff_scaling.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 对任意给定位移，旋转坐标将其转到横轴；圆盘与平方半径相位不变，面积积分也不变，所以传递比例只依赖 $d$。改换 $\beta$ 的符号时，(25.1) 中的余弦不变。这里余弦而非复指数能够单独出现，是因为中点坐标的几何权重关于 $u$ 为偶函数，相位差关于 $u$ 为奇函数；若瞳孔权重或相位不具备这些对称性，结论不能按此证明推广。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** $0\le U_d\le a$，所以 $1-|C_\beta(d)|\le2\beta^2d^2a^2$。固定 $\beta\ne0$ 时，在截止附近 $C_\beta(d)>0$，由 (25.4) 得实际亏量渐近 $\tfrac{16}{35}\beta^2d^2a^2$。二阶系数的比值是 $2/(16/35)=35/8$，所以用最坏的横坐标 $a$ 替换实际平方矩会高估亏量。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 用极坐标 $x=r\cos\theta$，
$$
     \mathbb E x^2
       =\frac1{\pi R^2}\int_0^R r^3\,dr\int_0^{2\pi}\cos^2\theta\,d\theta
       =\frac{R^2}{4}.
$$
当 $d\downarrow0$，(25.1) 的横向重叠分布趋于该均匀圆盘横向分布取绝对值之后的律，所以 $\mathbb E U_d^2\to R^2/4$。余弦二阶展开给
$1-C_\beta(d)=2\beta^2 d^2 \mathbb E U_d^2+O(d^4)$，因 $\beta$ 固定且 $U_d\le R$，误差确实对小 $d$ 一致。代入就得 (25.3)。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** (25.5) 的权重已经归一，故常数项为一。由二阶矩 $8/35$，$C_\infty(\kappa)=1-\tfrac{4}{35}\kappa^2+O(\kappa^4)$。将相位尺度 $\kappa=2\beta da$ 代入这个二阶项，亏量的系数为 $(4/35)\cdot4=16/35$，恰与 (25.4) 一致。这个比对只核对二阶项；(25.4) 本身的余量由固定 $\beta$ 时的直接展开负责。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 用 $1-|C_\beta|\le2\beta^2d^2a^2$，若 $|\beta|da\le1/2$，则比例至少为 $1/2$。但 $|H_\beta(d)|=|C_\beta(d)|H_0(d)\le H_0(d)$，且 $H_0(d)\to0$ 当 $d\uparrow2R$。所以比例即便接近一，绝对的归一化传递函数仍可以远小于 $1/2$。

</div>

## 第二十六章

[返回第二十六章习题](26_weighted_contrast_focus_and_aberration_projection.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 改动使 $Y_i$ 只增加常数 $-\boldsymbol v\cdot\boldsymbol d_i$。方差和协方差对其中一个变量加常数都不变，所以 $D,C,A$ 均不变。精确地，复传递在每个选定位移处只乘以 $e^{-i\varepsilon b\boldsymbol v\cdot\boldsymbol d_i}$，其模与原来相同，故整个亏量不变。普通原点强度不具有同样的倾斜不变性。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** $\operatorname{Cov}(X_i,Y_i)=-A_i b_i$，所以
$$
                 b_\ast=\frac{\sum_i\omega_i A_i b_i}{\sum_i\omega_i A_i}.
$$
第 $i$ 项的单频二次亏量离开它自己的最优点后，按 $A_i(b-b_i)^2$ 变化；即便名义权重 $\omega_i$ 相同，一个对焦点更敏感的读数也应该在合成最小值时占更大权。$A_i=0$ 的读数对 $b$ 无影响，允许在表达式里把这项删去。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 由 (26.3) 得 $b_{\rm stripe}=-6/5$，由 (26.4) 得 $b_{\rm ctr}=-6/7$。在单频重叠中 $a=1/4$，$A=4d^2a^2/3=3/16$。因最小点完成平方，改用 $b_{\rm ctr}$ 后加权方差和的增量为
$$
           A(b_{\rm ctr}-b_{\rm stripe})^2
                    =\frac3{16}\left(\frac{12}{35}\right)^2
                    =\frac{27}{1225}.
$$
MTF 亏量的二阶增量则是这个数乘 $\varepsilon^2/2$；方差和本身与其归一化反差损失不可混为一谈。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 纵向移动不改变横坐标，故所有重叠内 $Y=Q(x,y)-Q(x,y+d)=0$。因此各测量的 $A_i$ 都为零，而复传递本身也不含 $b$，不是只缺乏二阶响应。增加沿纵轴的测量次数仍不能重建这类焦点变化；需改变所观测的频率方向，或者使用另一种观测量。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 令 $b_c$ 为 $b_\ast$ 在 $[\ell,u]$ 上的截断值。对任何可行的 $b$，有 $(b-b_c)(b_c-b_\ast)\ge0$，所以
$$
 (b-b_\ast)^2-(b_c-b_\ast)^2
    =(b-b_c)^2+2(b-b_c)(b_c-b_\ast)\ge(b-b_c)^2.
$$
因此首项二次式相对于 $b_c$ 的增量至少为 $A(b-b_c)^2$。精确目标的最小点 $b_\varepsilon$ 的目标值不超过 $b_c$，而两点的渐近余量均为 $O(\varepsilon^4)$，所以 $A\varepsilon^2(b_\varepsilon-b_c)^2/2\le O(\varepsilon^4)$。对非零 $\varepsilon$，这给 $|b_\varepsilon-b_c|=O(|\varepsilon|)$；这个无需微分的界也包括截断值在区间端点的情形。

</div>

## 第二十七章

[回到本章习题](27_circular_pupil_encircled_energy_and_long_tails.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

在角积分中展开余弦，有 $J_0(U)=1-\tfrac12U^2\,\pi^{-1}\int_0^\pi\cos^2\theta\,d\theta+O(U^4)=1-U^2/4+O(U^4)$；直接展开其导数给 $J_1(U)=U/2+O(U^3)$。代入 (27.2)，得 $E(U)=U^2/4+O(U^4)$。在像面原点，归一化强度为 $(R^2/2)^2/(\pi R^2)=R^2/(4\pi)$；乘小圆面积 $\pi\rho^2$，同样得到 $R^2\rho^2/4$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

由 (27.2)，包围比例只取决于 $U=R\rho$。令 $U_e$ 为达到 $e$ 的半径参数，所求像面半径是 $U_e/R$，所以 $R$ 加倍使该半径减半。$E$ 对 $U>0$ 严格增加：它的导数非负，且 $J_1$ 不可能在任何非空区间恒等于零（解析性及零处首项）。因而同一比例对应唯一参数。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

截断期望是 $\mathbb E\min(X,K)=\int_0^K\Pr(X>r)\,dr$。将大 $r$ 的式子 $2/(\pi Rr)+O(r^{-2})$ 代入，得
$$
                    \mathbb E\min(X,K)=\frac2{\pi R}\log K+O(1).
$$
这里 $R$ 固定。积分尾部仅按对数增长，有限范围内增大感光面时，均值的增长可能很缓慢，不能据此断言存在全平面的极限。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

在 $U=u_1$ 时 $J_1(u_1)=0$，所以环内能量为 $1-J_0(u_1)^2$，环外为 $J_0(u_1)^2$。若 $J_0(u_1)$ 也为零，利用 $J_0'=-J_1$，会得到 Bessel 方程在正点 $u_1$ 的值和一阶导数均为零；线性常微分方程的唯一性使 $J_0$ 在 $(0,\infty)$ 恒零，与 $J_0(0)=1$ 矛盾。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

由圆盘振幅相减得 $\widehat P(\rho)=R[J_1(U)-aJ_1(aU)]/\rho$，其中 $U=R\rho$。归一化总能量是瞳孔面积 $\pi R^2(1-a^2)$，因此径向密度为
$$
         \frac{2[J_1(U)-aJ_1(aU)]^2}{(1-a^2)U}\,dU .
$$
分子方括号在小 $U$ 下等于 $(1-a^2)U/2+O(U^3)$，密度就是 $(1-a^2)U/2+O(U^3)$；积分得包围能量 $(1-a^2)U^2/4+O(U^4)$。

</div>

## 第二十八章

[回到本章习题](28_apodized_pupil_rms_width_and_dirichlet_ground_state.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

在圆盘内几乎处处有 $|\nabla P|=1/R$，所以梯度能量为 $\pi$。幅度平方的积分为
$$
             2\pi R^2\int_0^1 t(1-t)^2\,dt=\pi R^2/6 .
$$
由 (28.1) 得 $M_2(P)=6/R^2$。原点处径向形式不可经典求导，不妨碍弱梯度的这个平方积分。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

取 $t=r^2/R^2$，则 $2\pi r\,dr=\pi R^2\,dt$，故 $\int|P|^2=\pi R^2\int_0^1(1-t)^4\,dt=\pi R^2/5$。径向导数为 $-4r(1-t)/R^2$，所以 $\int|\nabla P|^2=16\pi\int_0^1 t(1-t)^2\,dt=4\pi/3$。结果为 $M_2=20/(3R^2)>6/R^2$。虽然这次的边界径向导数也降到零、比线性型更平，均方宽度反而更大。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

乘上 $e^{ib\cdot x}$ 使 Fourier 振幅由 $\widehat P(k)$ 变成 $\widehat P(k-b)$，因此像斑整体平移 $b$；模平方总量不变。原幅度径向，强度质心为零，平移后的质心为 $b$。从原点计算的均方半径增加 $|b|^2$（交叉项由于原质心为零而消失）；从各自质心计的均方半径完全一样。这不是把像斑本身变宽了。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

由定理 28.1，线性型瞳孔的 $M_2=6/R^2$ 不小于 $j_{0,1}^2/R^2$。若等号成立，线性型就必须在圆盘内等于一个非零常数倍的 $J_0(j_{0,1}r/R)$。两者连续，几乎处处相等即处处相等；但线性型在圆心有尖点，不可微，而后一函数在圆心光滑。所以不能取等，$j_{0,1}^2<6$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

若 $P_0+g$ 有有限均方半径，其零延拓在 $H^1(\mathbb R^2)$。由于 $g$ 也是 $H^1$ 函数，相减得到 $P_0\in H^1(\mathbb R^2)$；这与第27章证明的二阶矩发散矛盾。要让瞳孔零延拓有有限导数能量，必须处理孔口附近的跳跃，例如令幅度在孔内向边界连续渐暗并满足零迹，而不只调整中心。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** 对 $R_3^1$，$M=j=1$，有 $Q_{1,1}(t)=t^{-1}[t^2(t-1)]'=3t-2$，故 $R_3^1=3r^3-2r$。它在中心按一阶消失。对 $R_4^0$，$M=0,j=2$，有 $Q_{2,0}(t)=\tfrac12[t^2(t-1)^2]''=6t^2-6t+1$，故 $R_4^0=6r^4-6r^2+1$，中心不消失。两者在 $r=1$ 都取一。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** 用圆盘的径向权，
$$
 \int_0^1(2r^2-1)r\,dr=0.
$$
如果误把权换成 $dr$，积分变成 $2/3-1=-1/3$，这对函数不再正交。圆盘面积元 $r\,dr\,d\theta$ 给第一个权；第二个权等价于给每段同样长度的半径区间等量采样，不是均匀按面积采样。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 取
$$
 \frac{Z_n^m+Z_n^{-m}}{\sqrt2}
   =\sqrt{2(n+1)}\,R_n^m(r)\cos(m\theta),\qquad
 \frac{Z_n^m-Z_n^{-m}}{i\sqrt2}
   =\sqrt{2(n+1)}\,R_n^m(r)\sin(m\theta).
$$
因为两支复模态彼此正交且各为单位，以上组合也各为单位且正交。$n=m=1$ 时 $R_1^1=r$，因子为二，得到 $2r\cos\theta,2r\sin\theta$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 归一常值、两支倾斜及离焦的张成中，应减
$$
 A/3+B r\cos\theta+\frac A2(2r^2-1).
$$
从 $r^4=(6r^4-6r^2+1)/6+(2r^2-1)/2+1/3$ 可见余项是 $A R_4^0/6$；它与已选模态正交，故校正是唯一最优。均匀圆盘中 $\|R_4^0\|_D^2=1/5$，给残差平方 $A^2/180$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 均匀环上 $t=r^2$ 在 $[\eta^2,1]$ 上均匀，故 $2t-1$ 的均值为 $2(\eta^2+1)/2-1=\eta^2$。与常值正交、保持二次斜率的模式是 $2r^2-1-\eta^2$；若还需单位范数，可乘 $\sqrt3/(1-\eta^2)$。有中心遮挡时，原圆盘离焦已经不与常值正交，故不能把圆盘系数未经重算直接当作环上的正交校正。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** 由 $(rJ_1(\kappa r))'=\kappa rJ_0(\kappa r)$ 积分，$\int_0^1 rJ_0(\kappa r)\,dr=J_1(\kappa)/\kappa$。同一式分部积分给
$$
 \int_0^1 r^3J_0(\kappa r)\,dr
   =\frac{J_1(\kappa)}{\kappa}-\frac2\kappa\int_0^1r^2J_1(\kappa r)\,dr
   =\frac{J_1(\kappa)}{\kappa}-\frac{2J_2(\kappa)}{\kappa^2}.
$$
取二倍再减去第一式，剩下 $J_1/\kappa-4J_2/\kappa^2=-J_3/\kappa$，最后用 $J_1+J_3=4J_2/\kappa$。这与 $j=1$ 的径向负号和 $n=2$ 的 $(-i)^2=-1$ 一致。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 普通 Fourier 共轭性给 $\mathcal F[\bar P](\boldsymbol\kappa)=\overline{\mathcal F[P](-\boldsymbol\kappa)}$。若 $\varphi$ 是实中心偶函数，则 $P=e^{i\varphi}$ 中心偶，其 Fourier 变换也中心偶；并且 $\bar P=e^{-i\varphi}$，于是确可把 $-\boldsymbol\kappa$ 换成 $\boldsymbol\kappa$。求模平方后，反号得到相同图样。一般实相位的 $e^{i\varphi}$ 不一定中心偶，因而反号时的图样只保证是原图的中心反射，不能断言在固定焦平面坐标上完全相同。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** 对 $P_\varepsilon=e^{i\varepsilon\boldsymbol b\cdot\boldsymbol x}$，把它和 Fourier 核相乘，直接得到
$$
 A_\varepsilon(\boldsymbol\kappa)
     =A_0(\boldsymbol\kappa-\varepsilon\boldsymbol b),
 \qquad I_\varepsilon(\boldsymbol\kappa)
     =I_0(\boldsymbol\kappa-\varepsilon\boldsymbol b).
$$
这只是整个理想图样平移，没有改变形状。一阶项为 $-\boldsymbol b\cdot\nabla I_0$，因 $I_0$ 中心偶而中心奇，与实奇相位的 (30.2) 一致。原点读数可以在二阶才变，但不应据此推断整个图样对倾斜没有一阶响应。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** 若 $\varphi=\mu$ 恒定，入瞳 $e^{ibd+i\varepsilon\mu}$ 只比基准多一个整体的 $e^{i\varepsilon\mu}$ 因子，振幅多同一因子，模长不变；这是无论偏置大小、奇偶都成立的精确结论。在 (30.3) 的适用条件下，$F=\mu A_0$ 且 $L=\mu D$，故 $DF-A_0L=0$，与精确结论相容。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 焦心面积平均在 $t=r^2$ 上就是 $[0,1]$ 的均匀平均。令 $s=\sqrt3(b+\varepsilon)$，则
$$
 A_{b,\varepsilon}(0)
     =\int_0^1e^{is(2t-1)}dt=\frac{\sin s}{s},\qquad
 I_{b,\varepsilon}(0)=\left(\frac{\sin s}{s}\right)^2,
$$
在 $s=0$ 连续取一。由于 $\operatorname{sinc}^2(s)=1-s^2/3+O(s^4)$，直接微分该解析函数，在 $\varepsilon=0$ 的斜率是 $-2b+O(b^3)$。因 $d$ 的圆盘均值为零、$\langle d,d\rangle_D=1$，这也吻合 (30.3) 的焦心领先项。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 写 $Z_j=\sqrt{\mu_j/2}(X+iY)$，其中 $X,Y$ 是独立标准正态。$\tfrac12(X^2+Y^2)$ 的密度是 $e^{-y}$（$y>0$），故 $\mathbb P(I_j>x\mu_j)=e^{-x}$。其二阶矩由 $\int_0^\infty y^2e^{-y}dy=2$ 给出，得到 $\mathbb E I_j^2=2\mu_j^2$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** 记 $S=(I_1+I_2)/2$，均值仍为 $\mu$。两个自方差均为 $\mu^2$，协方差为 $\mu^2|\rho|^2$，所以
$$
\operatorname{Var}S=\frac{\mu^2}{2}(1+|\rho|^2),\qquad
K_S^2=\frac{1+|\rho|^2}{2}.
$$
零场相关时独立，得到 $1/2$；模为一时两点强度相同，得到 $1$，等权平均没有降低方差。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 设有 $r$ 个正特征值。对向量 $(\lambda_1,\ldots,\lambda_r)$ 与 $(1,\ldots,1)$ 用 Cauchy–Schwarz 得 $(\sum\lambda_j)^2\le r\sum\lambda_j^2$，等号恰在正特征值全相等时成立。两个独立斑点的加权协方差矩阵是对角的；等权下其两个正特征值与两个均值成相同比例。若均值不同，等号不能成立，所以 $m_{\rm eff}<2$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** 极坐标积分给出 $\int p=2\pi\int_0^\infty r e^{-r^2/(2b^2)}\,dr=2\pi b^2$，而 $p^2$ 的指数为 $-r^2/b^2$，故 $\int p^2=\pi b^2$。接收面中的物理长度比空间频率坐标大 $\lambda z$ 倍，因此
$$
A_{\rm coh}=(\lambda z)^2\frac{\int p^2}{(\int p)^2}
  =\frac{(\lambda z)^2}{4\pi b^2}.
$$

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** $|g(r)|^2=e^{-|r|^2/\ell^2}$，其二维积分为 $\pi\ell^2$。由大窗极限，边长 $L$ 时 $K_L^2\sim\pi\ell^2/L^2$，边长 $2L$ 时 $K_{2L}^2\sim\pi\ell^2/(4L^2)$。所以对比度平方在首项意义下降为四分之一，对比度本身约减半。衡量的是物理面积里包含多少相关面积；若仅在同一接收区域内采样更密，相关斑点不会因此增加。这里没有断言有限边长时两者严格相差四倍。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解。** 先将 $K^2(T)$ 写成 $T^{-2}\int_0^T\int_0^T r(t-u)\,du\,dt$。对上半三角取 $s=t-u\ge0$，固定 $s$ 的积分范围在另一个方向长度为 $T-s$；下半三角由偶性贡献同样多，故为 $2T^{-2}\int_0^T(T-s)r(s)ds$。再令 $s=Tu$，得 $2\int_0^1(1-u)r(Tu)du$。由于 $r(Tu)\to r(0)=1$ 且 $0\le r\le1$，支配收敛给出极限 $2\int_0^1(1-u)du=1$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解。** $r(s)=e^{-as}$（$s\ge0$），$a=2/\tau$。分部积分得到
$$
\int_0^T(T-s)e^{-as}ds=\frac{T}{a}-\frac{1-e^{-aT}}{a^2}.
$$
所以 $K^2(T)=2(aT-1+e^{-aT})/(aT)^2$。当 $aT=1$ 时为 $2/e$；当 $aT$ 大时，首项是 $2/(aT)=\tau/T$，绝对余项为 $O((aT)^{-2})$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解。** 设 $H(x)=2(x-1+e^{-x})/x^2$。将相关的模平方展开为
$$
r(s)=\alpha^2+2\alpha(1-\alpha)e^{-|s|/\tau}
       +(1-\alpha)^2e^{-2|s|/\tau}.
$$
三角积分对 $r$ 是线性的，常数不变；指数项分别以 $T/\tau$、$2T/\tau$ 代入 $H$。所以
$$
K^2(T)=\alpha^2+2\alpha(1-\alpha)H(T/\tau)
             +(1-\alpha)^2H(2T/\tau).
$$
由于 $H(x)\to0$，所求极限为 $\alpha^2$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解。** 总均值为 $150$，它也是理想模型中的散粒方差。校正后的信号涨落方差为 $3750-150=3600$；用信号均值而非总均值的平方归一化，给出 $K^2=3600/120^2=1/4$。若直接用总量比值则得到 $3750/150^2=1/6$。它一方面多算散粒方差，另一方面用背景抬高了分母，两个效应不必互相抵消。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解。** $F(T)=\int_0^T(T-s)r(s)ds$。一次微分时上端项消失，得到 $F'(T)=\int_0^T r(s)ds$；用 $r$ 连续性再微分可得 $F''(T)=r(T)$。中心差分是 $[F(T+h)-2F(T)+F(T-h)]/h^2$，三个读数的误差贡献最坏为 $4\varepsilon/h^2$，异号端点与中点误差可取到这个界。令 $g(s)=e^{-|s|/\tau}$，将相应的场 $Z(t)$ 乘以 $e^{i\omega t}$（固定 $\omega\ne0$），新场相关变成 $e^{i\omega s}g(s)$，但强度在每个时刻都不变，曝光曲线相同。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1　解。** 代 $\phi=\varepsilon\cos(\ell x)$、$I=I_0$ 入 (33.2)，得
$$
 \partial_z I(x,0)=\frac{I_0\varepsilon\ell^2}{\kappa}\cos(\ell x).
$$
从入射面往正 $z$ 走，初始时相位波峰变亮，波谷变暗，整个周期的平均亮度变化为零。这用的是入射面上的精确相位与强度，不需要将指数线性化。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2　解。** 因 $-\frac{d}{dx}[(1+\delta\cos x)\cos x]=\sin x+\delta\sin(2x)$，积分给
$$
 I(x)\phi'(x)=I(x)\cos x+C.
$$
周期性要求 $\int_0^{2\pi}\phi'=C\int_0^{2\pi}I^{-1}=0$，所以 $C=0$。取零均值，真解为 $\sin x$。若用常数强度 $1$，求的是 $-\widetilde\phi''=f$，其零均值解为 $\sin x+(\delta/4)\sin(2x)$。这里新增的二次谐波其实来自照明，而不是相位形状。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3　解。** 弱式为 $\langle f,v\rangle=I_0\int\nabla\phi\cdot\nabla v$，故取 $v$ 的梯度范数为一，绝对值上确界正是 $I_0\|\nabla\phi\|_2$；非零时沿 $\phi$ 归一化取到。也可从 Fourier 权重 $\|f\|_{-1,\diamond}^2=\sum_{q\ne0}|\widehat f(q)|^2/|q|^2$（按同一归一化理解）和 (33.5) 得到同样的等式。因此估计常数不能普遍改小。照明改为另一个常数时，$\widetilde\phi=I_0\phi/(I_0+\epsilon)$，所以梯度差为 $-\epsilon\nabla\phi/(I_0+\epsilon)$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4　解。** $\partial_z u=-i\ell^2u/(2\kappa)$、$\Delta u=-\ell^2 u$，与近轴方程一致。两个 $\ell$ 的场在 $z=0$ 之比是 $e^{ix}$，不是常数。若 $\ell=1$ 有一个周期实相位，则其一圈导数积分应为零；实际上 $\operatorname{Im}(u_x/u)=1$，积分为 $2\pi$。定理只反演存在周期实相位的类，因而没有保证恢复这个坡度。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5　解。** 支撑分开使 $a\bar b,a\Delta b,b\Delta a$ 恒为零，故 $I=a^2+b^2$，而 $\bar u_\theta\Delta u_\theta=a\Delta a+b\Delta b$ 为实，(33.1) 给 $\partial_z I=0$。经过线性传播后，若 $A=P_z a$、$B=P_z b$ 在某点都不为零，则强度在那里为 $|A|^2+|B|^2+2\Re(e^{i\theta}\overline A B)$；第三项会随 $\theta$ 变，说明此处的相对相位已可以由适当的干涉数据分辨。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1　解。** 例如取 $\widehat a=\sin\chi$、$\widehat\varphi=-\cos\chi$，则正距离读数 $2(\cos\chi\sin\chi-\sin\chi\cos\chi)=0$。对反距离，由于余弦不变而正弦反号，此时的读数是 $4\sin\chi\cos\chi\ne0$。若直接在周期模型里造实信号，就在相反频率处放共轭系数；式 (34.1) 对两个频率都保持同一实偶乘子。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2　解。** 令 $\nu=|\xi|^2/(2\kappa)$、$\theta=\nu h$、$\theta'=\nu h'$。由 (34.1)，$(I^{(1)}(h)-I^{(1)}(-h'))/4$ 的振幅乘子是 $(\cos\theta-\cos\theta')/2$，相位乘子是 $(\sin\theta+\sin\theta')/2$。若 $h'=h+\delta$，固定频率下振幅乘子为 $\delta\nu\sin\theta/2+O(\delta^2)$。只有相同绝对距离时，振幅项才为整个频谱精确抵消。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3　解。** 三个比例依次是 $2/\pi$、$0$、$-2/(3\pi)$。由 $1-\cos t\le t^2/2$ 得
$$
 \frac{\sin\theta}{\theta}=\int_0^1\cos(u\theta)\,du
 \ge1-\theta^2/6 .
$$
所以若 $h R^2/(2\kappa)\le\sqrt{6\eta}$，所有题设频率的比例都不小于 $1-\eta$。这是只控制几何差分偏差的充分条件，不包含噪声大小。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4　解。** 取 $r_m^2=2\kappa\pi q_m/h_1$，则第一组相位为 $\pi q_m$，第二组相位为 $\pi\sqrt2\,q_m$。二项式展开与共轭给 $p_m-q_m\sqrt2=(1-\sqrt2)^m$，故
$$
 |\sin(\pi\sqrt2\,q_m)|
  =|\sin(\pi[\sqrt2\,q_m-p_m])|
  \le\pi(\sqrt2-1)^m .
$$
所以 $r_m$ 上 $W\to0$，但在有限非零半径两项不可能同时为零。若 $h_2=2h_1$，任何第一组相位为正整数倍 $\pi$ 的半径都会让第二组也恰好为零。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5　解。** 设 $a=h r_{\min}^2/(2\kappa)$、$c=r_{\max}^2/r_{\min}^2>1$，整个相位区间为 $[a,ca]\subset(0,\pi)$。正弦在这里非负且凹，所以最小值为 $\min(\sin a,\sin ca)$。两端之差
$$
 \sin ca-\sin a=2\cos((c+1)a/2)\sin((c-1)a/2)
$$
在 $a<\pi/(c+1)$ 时为正，此时最小端 $\sin a$ 随 $a$ 增大；在 $a>\pi/(c+1)$ 时为负，此时 $ca>\pi/2$，最小端 $\sin ca$ 随 $a$ 下降。故最佳为
$$
 h=\frac{2\pi\kappa}{r_{\min}^2+r_{\max}^2},\qquad
 \min|\sin\theta|=\sin\frac{\pi r_{\min}^2}{r_{\min}^2+r_{\max}^2}>0 .
$$
这只优化了固定噪声尺度的第一带最坏对比度，并不等同于连光量、曝光和传播模型误差一起优化。

</div>

## 第三十五章

[返回第三十五章](35_paraxial_wigner_marginals_and_exact_quadratic_transport.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

逆变换给
$$
 u(a)\overline{u(b)}
 =\int_{\mathbb R} e^{ip(a-b)/\varepsilon}\,W_u((a+b)/2,p)\,dp .
$$
固定有光的 $b$ 后，利用 $a=b$ 的值知 $|u(b)|>0$，人为把 $u(b)$ 选为这个正数。于是将右式除以该数就恢复任一 $a$ 处的 $u(a)$。换成 $e^{i\chi}|u(b)|$ 会使所有重建值乘同一相位；因为锚点 $b$ 的相位一旦给出每个 $a$ 都被确定，除此之外没有新的自由度。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

两点的附加乘积是 $e^{ip_0 y/\varepsilon}$，因此 $W_{\widetilde u}(x,p)=W_u(x,p-p_0)$。位置亮度不变；角边缘变成 $|\widehat u_\varepsilon(p-p_0)|^2$。将新 $W$ 乘 $p$ 积分并代 $p=q+p_0$，得到
$\int p\,W_{\widetilde u}dp=\int pW_u dp+p_0|u|^2$。从算符方向也可核对：$\overline{\widetilde u}\,\widetilde u_x=\bar u u_x+i p_0|u|^2/\varepsilon$，其虚部乘 $\varepsilon$ 正好增加同一项。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

若 $u(-x)=\sigma u(x)$，$\sigma=\pm1$，则
$$
 W_u(0,0)=\frac{\sigma}{2\pi\varepsilon}\int|u(y/2)|^2\,dy
         =\frac{\sigma}{\pi\varepsilon}.
$$
结果与振幅归一化一致，并不会被它消掉。奇函数在原点的强度为零，因 (35.3) 在 $x=0$ 对整个 $p$ 轴积分为零，负贡献由别的方向的正贡献抵消；探测光强需要完成这一边缘积分，并不测取某个单独的带符号值。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

透镜矩阵是 $L=\begin{pmatrix}1&0\\-1/f&1\end{pmatrix}$，自由传播矩阵是 $D=\begin{pmatrix}1&z\\0&1\end{pmatrix}$。按题意先 $L$ 后 $D$，正向变换和分布拉回分别是
$$
 DL=\begin{pmatrix}1-z/f&z\\-1/f&1\end{pmatrix},\qquad
 W_{\mathrm{out}}(x,p)=W_{\mathrm{in}}\!\left(x-zp,\,x/f+(1-z/f)p\right).
$$
拉回用 $(DL)^{-1}$，不能用正向 $DL$ 代入。反过来得到 $LD=\begin{pmatrix}1&z\\-1/f&1-z/f\end{pmatrix}$，当 $z/f\neq0$ 时不同。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

精确展开得 $V(x+y/2)-V(x-y/2)=g x^3 y+g x y^3/4$。Fourier 变换中 $y^3$ 对应 $(i\varepsilon)^3\partial_p^3$，与 (35.6) 的 $-i/\varepsilon$ 相乘为 $-\varepsilon^2\partial_p^3$。所以
$$
 \partial_z W+p\partial_x W-gx^3\partial_p W
 =-\frac{\varepsilon^2 g x}{4}\partial_p^3 W.
$$
若右尾和左尾迅速衰减，两个纯 $p$ 微分项的积分都为零，得到 $\partial_z I+\partial_x(\int p W\,dp)=0$，按 (35.4) 即所需式子。通量守恒并不意味着分布本身完全按经典轨线搬运。

</div>

## 第三十六章

[返回第三十六章](36_beam_second_moments_emittance_and_finite_focus.md#习题)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

用定理 36.2 的 $F=(x-\bar x)u,\ G=(-i\varepsilon\partial_x-\bar p)u$，
$$
 \langle[a(x-\bar x)+b(p-\bar p)]^2\rangle_W
 =a^2\|F\|^2+2ab\,\operatorname{Re}\langle F,G\rangle+b^2\|G\|^2
 =\|aF+bG\|^2.
$$
这是一个关于特定二次试验函数的积分恒等式，足以保证 $\Sigma$ 半正定；要推得整张图非负，则需要对任意非负局域试验函数都给出这样的正性。第 35 章的奇振幅给出实际反例。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

直接微分 (36.4) 得 $G=(\alpha+i\varepsilon/(2A))F$。于是
$$
 \sigma_{xp}=\operatorname{Re}\langle F,G\rangle=\alpha A,\qquad
 \sigma_p^2=\|G\|^2=\alpha^2 A+\frac{\varepsilon^2}{4 A}.
$$
所以 $A\sigma_p^2-\sigma_{xp}^2=\varepsilon^2/4$。若 $\alpha<0$，交叉矩为负且 $\sigma_p^2>0$，从 (36.5) 的极小点 $z_*=-\alpha A/\sigma_p^2$ 可知束腰在入口之后。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

透镜后交叉矩 $-4/2=-2$，方向方差 $1+4/2^2=2$。所以实际束腰在 $z_*=1$，代 $\sigma_x^2(z)=4-4z+2z^2$ 得最小方差 $2$。标称焦面 $z=f=2$ 的方差是 $4$。透镜前后的行列式都是 $4$，而 $\varepsilon^2/4=1$；该束并未达到最小发射度。题目给的三项矩足以回答位置和宽度，但不能由此猜测光斑的具体轮廓。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

由光线方程 $x''+\omega^2x=0$，
$$
 S_z=
 \begin{pmatrix}
 \cos(\omega z)&\sin(\omega z)/\omega\\
 -\omega\sin(\omega z)&\cos(\omega z)
 \end{pmatrix}.
$$
因此
$$
 \sigma_x^2(z)=\sigma_x^2\cos^2(\omega z)
  +2(\sigma_{xp}/\omega)\sin(\omega z)\cos(\omega z)
  +(\sigma_p^2/\omega^2)\sin^2(\omega z).
$$
重写成常数加 $\cos(2\omega z),\sin(2\omega z)$ 的线性组合，恰当 $\sigma_p^2=\omega^2\sigma_x^2$ 且 $\sigma_{xp}=0$ 时不变。这只说明缩放坐标 $(\sqrt\omega x,p/\sqrt\omega)$ 中的二阶矩旋转对称。一个具体反例是在这个平面取四个不相干的同形圆高斯束，以同一半径 $r>0$ 放在横、纵轴的四端。它们的中心均值为零、中心的协方差是 $(r^2/2)I$，混合的总协方差也为圆形；然而混合分布只具有四重旋转对称性，并不随任意转角保持。比如其中由束心贡献的投影四阶矩在横轴方向为 $r^4/2$，在对角方向为 $r^4/4$，所以整个分布确实会随 $S_z$ 旋转。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

各束的协方差为 $\operatorname{diag}(A,\varepsilon^2/(4A))$，彼此方向均值都相同，故束心散布只增加位置方差 $d^2$，不增加交叉矩。由 (36.8)，
$$
 \det\Sigma=(A+d^2)\frac{\varepsilon^2}{4A}
           =\frac{\varepsilon^2}{4}\left(1+\frac{d^2}{A}\right).
$$
只有 $d=0$ 时两束中心重合，混合还能达到原来的下界。两束各自不扩大并不代表整体相空间面积也保持在衍射极限。

</div>
<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1　解。** 基模的振子能量为 $d/2$，故 $V(\theta,\mathbf Y)=e^{-id\theta/2}\pi^{-d/4}\exp(-|\mathbf Y|^2/2)$。由于 $1+i\tau=b e^{i\theta}$，且 $(1+i\tau)^{-1}=(1-i\tau)/b^2$，代入 (37.1) 即得题给形式。写 $B=1+i\tau$，计算 $i\partial_\tau U=U[d/(2B)-|\mathbf X|^2/(2B^2)]$，而 $\Delta U=U[-d/B+|\mathbf X|^2/B^2]$，所以满足自由方程，且 $\tau=0$ 给原高斯。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2　解。** $A^\dagger h_0=\sqrt2 y h_0$，所以 $\Phi_{10}(\mathbf X)=\sqrt{2/\pi}\,X_1 e^{-|\mathbf X|^2/2}$。其阶数为 $1$，基模阶数为 $0$，传播复系数的相对 Gouy 相位为 $-\theta=-\arctan(z/z_R)$；在 $z=z_R$ 取 $-\pi/4$。这是系数的相位差；若直接逐点比较，还需考虑 $X_1$ 的符号。在传播后节点仍是 $X_1=0$，因为缩放及公共相位都不会移掉这一零因子。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3　解。** 腰面是 $\sqrt{2/\pi}(X_1\cos\alpha+X_2\sin\alpha)e^{-|\mathbf X|^2/2}$，节点线满足 $X_1\cos\alpha+X_2\sin\alpha=0$。二模式的总阶都是 $1$，共同乘 $e^{-2i\theta}$，径向曲率也是同一因子，而且缩放统一。归一化坐标中的节点方程不变；旋转角为零，不会因为两别的坐标方向而自动多出相对 Gouy 相位。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4　解。** $y=(A+A^\dagger)/\sqrt2$，$P_y=-i\partial_y=(A-A^\dagger)/(i\sqrt2)$；在 $h_n$ 上，$A^2,(A^\dagger)^2$ 的期望为零，而 $A^\dagger A,AA^\dagger$ 分别为 $n,n+1$。于是均值均为零，$\langle y^2\rangle=\langle P_y^2\rangle=n+1/2$，且 $\langle(yP_y+P_y y)/2\rangle=0$。若 $x=sy,\ \kappa=P_y/s$，则 $\sigma_x^2=s^2(n+1/2)$，$\sigma_\kappa^2=(n+1/2)/s^2$。使用波数的发射度为 $n+1/2$；第 36 章的方向坐标 $p_x=\kappa/k$ 使它再除以 $k$，即 $(n+1/2)/k$，只有 $n=0$ 达到该方向约定下的下界 $1/(2k)$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5　解。** 归一化 Gaussian Fourier 积分给 $\mathcal F_1 h_0=h_0$，且 $\mathcal F_1(yf)=i\partial_\xi\mathcal F_1 f$、$\mathcal F_1(\partial_y f)=i\xi\mathcal F_1 f$。所以 $\mathcal F_1 A^\dagger=-i A^\dagger\mathcal F_1$，递推得 $\mathcal F_1 h_n=(-i)^n h_n$。对 $d$ 维积模，总阶 $N$ 的振子相乘因子在 $\theta\to\pi/2$ 时趋于 $e^{-id\pi/4}(-i)^N$，恰为全维 Fourier 乘固定相位。任一 $L^2$ 初值按积模展开，由系数平方可和、模的相位因子绝对值均为一，可先取有限和再控制尾部，得到所求的 $L^2$ 极限。

</div>

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1　解。** $\Phi_{10}=\sqrt{2/\pi}\,X_1e^{-r^2/2}$，$\Phi_{01}=\sqrt{2/\pi}\,X_2e^{-r^2/2}$。叠加后为 $\pi^{-1/2} r e^{-r^2/2}e^{\pm i\varphi}$，根据 (38.1) 就是 $\Psi_{0,\pm1}$。两者强度相同，均为 $r^2e^{-r^2}/\pi$，但环绕中心时相位分别累积 $+2\pi$、$-2\pi$。它们总阶同为一，所以单模 Gouy 相位同为 $-2\theta$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2　解。** 多项式公式给 $L_1^2(s)=3-s$，非平凡径向节点在 $r=\sqrt3$（腰面缩放坐标），传播后物理半径为 $s_0 b\sqrt3$，这里 $s_0$ 表示上一章选定的横向物理尺度，避免同多项式的自变量 $s$ 混用。总阶 $N=4$，故 Gouy 相位是 $-5\theta$。在任意不碰零点的圆上，径向因子为固定非零实数，角函数仍是 $e^{2i\varphi}$；从正径向因子换到负因子只多整体相位 $\pi$，不改圆周总相位变化 $4\pi$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3　解。** 写归一化态 $(\Psi_{p,\ell}+e^{i\delta}\Psi_{p,-\ell})/\sqrt2$。两模式正交，且 $L_z$ 本征值相反，所以期望为 $(\ell-\ell)/2=0$。若径向因子为 $R(r)$，强度为 $2R(r)^2\cos^2(\ell\varphi-\delta/2)$，沿圆周有 $2\ell$ 个极大花瓣；在径向零点处本来没有可辨的花瓣。两者总阶均为 $2p+\ell$、共同曲率也相同，故在归一化坐标中图样不旋转。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4　解。** 两模式的 $(N_1,\ell_1)=(0,0)$、$(N_2,\ell_2)=(2,-2)$，腰面实系数同号且 $p=0$ 时径向因子在正半径上同号。交叉项含 $\cos(-2\varphi-2\theta)$，条纹极大满足 $\varphi=-\theta$ 模 $\pi$。从 $\theta=0$ 到 $\theta=\pi/4$，旋转 $-\pi/4$，按通常 $\varphi$ 正向而言是反向。每一固定非零环上有两个极大花瓣，彼此间隔 $\pi$，所以标签未标记时旋转角本身只确定模 $\pi$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5　解。** 记 $K=\tfrac12\int|\nabla\Psi|^2$、$Q=\tfrac12\int r^2|\Psi|^2$。二维缩放保持 $L^2$ 范数，使 $K$ 乘 $e^{2\eta}$ 而 $Q$ 乘 $e^{-2\eta}$，故缩放后的能量期望是 $e^{2\eta}K+e^{-2\eta}Q$。在归一化本征态处，能量泛函的一阶变分为零（可由 $(H-E)\Psi=0$ 和范数不变直接求导），故 $2K-2Q=0$。又 $K+Q=E=2p+|\ell|+1$，所以 $\langle r^2\rangle=2Q=E$。传播时物理坐标为 $s b\,\mathbf Y$，因此均方半径为 $s^2 b^2(2p+|\ell|+1)$。这与 Gouy 相位的总阶相同，却是可由强度单独观察的二阶量。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

由 (39.4)，$U(0)=1/2$，$U'(X)=e^{i\pi X^2/2}/(1+i)$，所以 $U'(0)=(1-i)/2$。对 $I=|U|^2$ 求导有 $I'=2\operatorname{Re}(\bar U U')$，故 $I(0)=1/4$、$I'(0)=1/2$。由于 $X=x\sqrt{2/(\lambda z)}$，在几何边缘处实际长度方向的斜率为
$$
 \left.\frac{dI}{dx}\right|_{x=0}=\frac12\sqrt{\frac2{\lambda z}}.
$$
其量纲为长度的倒数。这里使用的 $I$ 已经以无阻挡单位包络的光强作了归一化。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

互补关系给 $U(-X)=1-U(X)$，故
$$
 I(X)+I(-X)=|U(X)|^2+|1-U(X)|^2
 =1-2\operatorname{Re}U(X)+2|U(X)|^2.
$$
在 $X=0$，两个强度都是 $1/4$，所以和为 $1/2$ 而不是 $1$。但实际相干相加的振幅为 $U(X)+U(-X)=1$，取模平方得 $1$。在此过程中还包括 $2\operatorname{Re}[U(X)\overline{U(-X)}]$ 这个交叉干涉项，它在 $X=0$ 等于 $1/2$，刚好补足上述差值。分别测量两种互补遮挡的强度与合并复振幅是不同操作。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

令 $k_0=\sqrt{2/(\lambda z)}$。狭缝的透射函数在几乎处处意义下等于 $\mathbf1_{\{x'\ge a\}}-\mathbf1_{\{x'\ge b\}}$，故由传播核的平移与线性性，
$$
 u(x)=U(k_0(x-a))-U(k_0(x-b)).
$$
取宽度 $d=b-a>0$，中心为零，则 $a=-d/2,b=d/2$，并令 $X=k_0x$。Taylor 展开给
$$
 u(x)=k_0d\,U'(X)+O(d^3)
 =\frac d{\sqrt{\lambda z}}e^{i(\pi X^2/2-\pi/4)}+O(d^3)
$$
（固定 $x,z,\lambda$）。由此归一化强度的首项为 $d^2/(\lambda z)$。此处狭缝宽趋零的局部展开不应外推至任意大的 $x$；固定 $x$ 时的余项界才是所用论证。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

代入 $A=|x|\sqrt{2/(\lambda z)}$，阴影侧强度的首项为
$$
 I(x)=\frac{\lambda z}{4\pi^2x^2}+O(|x|^{-4})
 \qquad(x\to-\infty;\lambda,z\text{ 固定}).
$$
亮侧主振荡项的幅度 $\sqrt2/(\pi A)$ 则为 $\sqrt{\lambda z}/(\pi x)$，按 $x^{-1}$ 而非 $x^{-2}$ 衰减。原阴影侧只有小的场振幅，其强度是该振幅的平方；亮侧的小衍射场与单位振幅的参考波发生相干干涉，所以首项来自一阶交叉项。这两个渐近关系都以傍轴传播公式为起点，未据此宣称实际无限远横向位置仍符合物理近似。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

令主相位 $\Phi(A)=\pi A^2/2+\pi/4$，相邻同相位值满足 $\Phi(A')-\Phi(A)=2\pi$，即 $A'^2-A^2=4$。取 $A'=\sqrt{A^2+4}$，间距为
$$
 A'-A=\frac4{\sqrt{A^2+4}+A}\sim\frac2A.
$$
所以主振荡相位的条纹间距随无量纲位置增大而变小。这是首项相位的位置规律；完整强度还具有振幅随位置变化的效应、非振荡二次项和更高阶余项，其真正极值位置不必严格等于主相位的整数周期位置。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

轴上强度为零时 $F=2n\pi$，而 $F>0$，故 $n=1,2,\ldots$，距离为 $z=a^2/(2n\lambda)$。圆片对应复振幅为 $e^{iF}=1$。强度达到 $4$ 时 $F=(2n+1)\pi$，其中 $n=0,1,\ldots$，距离 $z=a^2/[(2n+1)\lambda]$，互补圆片复振幅为 $e^{iF}=-1$。它们的圆片轴上强度均为 $1$。这列距离属于标量 Fresnel 模型中的精确零点和极大值；在实际超近距离等不适合傍轴近似的情况下，不能把它们无限制地当作完整波动边界问题的结论。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

由 (40.1)、(40.3)，分开测量的两种轴上强度之和为 $1+4\sin^2(F/2)$，范围为 $[1,5]$。相干相加的复振幅是 $(1-e^{iF})+e^{iF}=1$，其强度恒为 $1$。二者相差的是
$$
 2\operatorname{Re}[(1-e^{iF})e^{-iF}]
 =2(\cos F-1)=-4\sin^2(F/2).
$$
这个交叉项总非正，恰使轴上合并后的光强恢复单位值。分别测的强度和不能代表相干场合并后的光强。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

角平均里奇数次 $\cos^j\varphi$ 项平均为零，而 $\mathbb E\cos^2\varphi=1/2$，$\mathbb E\cos^4\varphi=3/8$。将 $e^{-iv\cos\varphi}$ 展开到五次（奇项平均零），得到
$$
 J_0(v)=1-\frac{v^2}{2!}\frac12
           +\frac{v^4}{4!}\frac38+O(v^6)
 =1-\frac{v^2}4+\frac{v^4}{64}+O(v^6).
$$
Taylor 余项对角变量一致，因为 $|\cos\varphi|\le1$。在 (40.4) 中 $v=2\alpha rs$，且固定 $a,\alpha$ 时 $0\le s\le a$，故余项受常数乘 $r^6s^6$ 控制；乘 $s$ 及模长为 $1$ 的相位后仍可在有限径向区间积分。于是可以逐项展开，并且余项保持为 $O(r^6)$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

旋转对称性给出平均值
$$
 A(R)=\frac{2}{R^2}\int_0^R I_B(r)r\,dr.
$$
代入 (40.5) 并积分：
$$
 A(R)=\frac2{R^2}\left[\frac{R^2}{2}
      -2\alpha^2a^2\frac{R^4}{4}+O(R^6)\right]
 =1-\alpha^2a^2 R^2+O(R^4).
$$
由于模型中的轴中心是局部极大点，在够小的观测圆盘上，平均强度确实比正中央的单位值略低。但这个结论只控制缩小到光轴附近的区域，不自动描述更大观测区域内的环形条纹。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

记共同的半径平方差为 $D>0$。由 (40.6)，两者轴上强度都是 $4\sin^2(\alpha D/2)$。对内半径 $a$、外半径 $b=\sqrt{a^2+D}$ 的任一环，用 (40.5) 作外圆孔减内圆孔，得
$$
 u_{\mathrm{ann}}(r)=e^{i\alpha a^2}(1-e^{i\alpha D})
 +\alpha^2 e^{i\alpha a^2}
    [(a^2+D)e^{i\alpha D}-a^2]r^2+O(r^4).
$$
所以二次系数一般含 $a^2$。甚至把其模长平方除以 $\alpha^4$ 后得到
$$
 D^2+2a^2(a^2+D)[1-\cos(\alpha D)].
$$
当 $\alpha D$ 不是 $2\pi$ 的整数倍时它严格随 $a^2$ 增大。这说明相同环面积可有相同轴上光强，却有不同轴附近复振幅变化；仅知道轴上强度不足以识别环形孔径的几何形状。

</div>

## 第41章　Fourier 变换怎样从谐振子谱自然地延伸为任意实角度的酉变换

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

逐 Hermite 模态 $\mathcal U_\alpha\mathcal U_{-\alpha}$ 的乘子为 $e^{-in\alpha}e^{in\alpha}=1$，由完备性得恒等。$\mathcal U_{3\pi/2}=\mathcal U_{-\pi/2}$（$2\pi$ 周期），又 $\mathcal U_{\pi/2}=\mathcal F$，群的逆性质给 $\mathcal U_{-\pi/2}=\mathcal F^{-1}$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

输出一般为 $(h_0+e^{-2i\alpha}h_2)/\sqrt2$。四个角依次给 $(h_0+h_2)/\sqrt2$、$(h_0-i h_2)/\sqrt2$、$(h_0-h_2)/\sqrt2$、$(h_0+h_2)/\sqrt2$。$h_n$ 实，所以强度交叉项为 $h_0h_2\cos2\alpha$，在所列四角中仅 $\alpha=\pi/4$ 时恰消失。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

$M_\alpha$ 是乘单位模相位，保持 $L^2$ 范数且逆为其共轭相位。$\mathcal D_s g(x)=s^{-1/2}g(x/s)$ 由换元保持范数、逆为 $\mathcal D_{1/s}$；Fourier 由 Plancherel 为酉，常相位也保持范数且可逆。因此 (41.4) 的复合酉。$\alpha=\pi/2$ 时 $\cot\alpha=0$ 使两相位乘法恒等、$\sin\alpha=1$ 使扩张恒等，常相位也为一，剩下 Fourier 变换。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

代 $h_0(y)=\pi^{-1/4}e^{-y^2/2}$，令 $A=1-i\cot\alpha$、$B=-ix\csc\alpha$，则积分因子为 $\sqrt{2\pi/A}\exp(B^2/(2A))$。由于 $A=e^{i(\alpha-\pi/2)}/\sin\alpha$，其平方根支使候选核的常系数与 Gaussian 积分系数准确抵消。余项指数 $i x^2\cot\alpha/2+B^2/(2A)=-x^2/2$，故输出 $h_0(x)$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

差商的第 $n$ 个系数为 $e^{-in\alpha}\langle h_n,f\rangle(e^{-inh}-1)/h$，当 $h\to0$ 逐项趋 $-in e^{-in\alpha}\langle h_n,f\rangle$。由 $|e^{-inh}-1|\le n|h|$，差商系数及目标导数均被 $n|\langle h_n,f\rangle|$ 控制；其平方和有限。对平方差用支配收敛即得 $L^2$ 导数，正是 $-i\mathcal N\mathcal U_\alpha f$。

</div>

## 第42章　分数 Fourier 群怎样在位置和频率之间旋转，并保持二阶不确定性面积

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$\mathcal U_\alpha^*A^\dagger\mathcal U_\alpha h_n=e^{-in\alpha}\sqrt{n+1}e^{i(n+1)\alpha}h_{n+1}=e^{i\alpha}A^\dagger h_n$。结合 $A$ 的对应乘子 $e^{-i\alpha}$，$Q$ 共轭为 $(e^{-i\alpha}A+e^{i\alpha}A^\dagger)/\sqrt2=Q\cos\alpha+P\sin\alpha$，与 (42.1) 一致。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

$\Sigma$ 的本征值为 $3$、$1$。在 $\alpha=\pi/4$，$R_\alpha=\frac1{\sqrt2}\begin{pmatrix}1&1\\-1&1\end{pmatrix}$，第一行取大本征方向、第二行取小本征方向，得到 $R_\alpha\Sigma R_\alpha^{\mathsf T}=\operatorname{diag}(3,1)$。两者行列式均为 $3$，协方差则旋转为零。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

由 (42.8)，$V_Q=1/4,V_P=5/4,C=1/4$，行列式为 $5/16-1/16=1/4$。若 $\kappa=0$，则 $V_Q=1/4$ 不变、$V_P=1$、$C=0$，行列式仍为 $1/4$。二次相位使频率方差和对称协方差增大，但不改变该不确定性面积。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

$Qh_n=(\sqrt n h_{n-1}+\sqrt{n+1}h_{n+1})/\sqrt2$、$Ph_n=(\sqrt n h_{n-1}-\sqrt{n+1}h_{n+1})/(i\sqrt2)$。由正交性两均值为零，平方范数均 $[n+(n+1)]/2=n+1/2$。交叉内积 $[n-(n+1)]/(2i)=i/2$ 为纯虚，故 $C=0$，行列式 $(n+1/2)^2$，仅 $n=0$ 时达 $1/4$ 的等号。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

由 (42.4)、(42.5)，所有角度的位置方差恰取协方差矩阵的单位向量二次型，最大和最小是两个本征值 $v_+,v_-$。它们的积是 $\det\Sigma\ge1/4$。达到等号恰为定理42.3 的行列式等号条件，即函数属于具有正衰减参数的复 Gaussian 形式 (42.7)。该等价不要求 $C=0$。

</div>
