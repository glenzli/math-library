# 第十七章　奇异层的余留如何记录周期与返回映射

在上一章的局部坐标里，余留只是一个 $d\theta$；但沿整块奇异层走一圈后，角度可以累计一个不为零的周期。删去极点因此并非单纯的局部平滑：余留可作为一个额外的上同调类留在全局上。当这些周期恰好适配一个圆周时，奇异层可以沿圆切开，把每张辛叶的返回写成一个映射环面；若两个基本周期没有共同单位，同样光滑的局部模型却可能长出稠密叶。

## 17.1　从对数形式中分离普通形式

设 $Z$ 是无边界流形 $M$ 内的紧、嵌入且余定向的超曲面，给它选定乘积领圈 $(-\epsilon,\epsilon)\times Z$，记其中的投影为 $\operatorname{pr}_Z$。余定向保证可以全局选法向正向，并沿它构造领圈。记普通形式为 $\Omega^\bullet(M)$，第十六章的 $b$ 形式为 $\Omega_b^\bullet(M,Z)$，二者都用实系数。普通形式自然嵌入 $b$ 形式：例如 $dx=x(dx/x)$。任意 $k$ 次 $b$ 形式在领圈内写成
$$
\eta=\frac{dx}{x}\wedge a(x)+b(x),\qquad
\operatorname{Res}(\eta)=a(0).
$$
定义与领圈的选择相容：换成 $x'=u x$ 时 $dx'/x'-dx/x$ 为普通形式，其余坐标变化只将 $a(0)$ 按 $Z$ 上普通形式的规则换写。零余留等价于 $a(x)=x \widetilde a(x)$，因此恰好刻画 $b$ 形式中的普通形式。要注意余留与微分差一个负号：
$$
\operatorname{Res}(d_b\eta)=-d_Z\operatorname{Res}(\eta).
\tag{17.1}
$$
展开微分时，唯一可能的附加项 $x\partial_x b$ 在零层消失，这就给出（17.1）。

**定理 17.1（领圈余留分裂）。** 选定一个在零附近等于一、在领圈外缘附近为零的光滑截断 $\chi(x)$，则每个 $\eta\in\Omega_b^k(M,Z)$ 可唯一写成
$$
\eta=\eta_{\rm ord}+S(a),\qquad
a=\operatorname{Res}(\eta),\qquad
S(a)=\chi(x)\frac{dx}{x}\wedge \operatorname{pr}_Z^*a ,
\tag{17.2}
$$
其中 $\eta_{\rm ord}$ 是普通形式，$S(a)$ 在领圈外取零。该分解给
$$
H_b^k(M,Z)\cong H_{\rm dR}^k(M)\oplus H_{\rm dR}^{k-1}(Z).
\tag{17.3}
$$
这里 $H_b$ 只指 $b$ 形式的外微分上同调；对 $k=0$，第二项按零理解。

**证明。** $S(a)$ 的余留是 $a$，所以 $\eta-S(a)$ 无余留，从而是普通形式。若有两个分解，先取余留再相减即得唯一性。因 $d\chi$ 正比于 $dx$，有 $d_b S(a)=-S(d_Za)$。所以微分在两分量上分别是普通外微分和负的 $d_Z$，闭性和恰当性可分别判断。更具体地，若 $a=d_Zc$，则 $S(a)=-d_b S(c)$；反向若 $\eta=d_b\xi$，将 $\xi$ 按（17.2）拆开，两个分量都是对应的恰当形式。由此得（17.3）。$\square$

因此余留在一条闭路上的积分不会被加上 $b$ 恰当项而改变。普通分量的这份具体拆法用了领圈和截断，比较两个候选代表时要用同一个选择。此分裂的通常表述见 [Guillemin、Miranda 与 Pires](https://arxiv.org/abs/1206.2020) 的 $b$ de Rham 部分。

**例 17.1。** 对标准球面 $S^2$ 的赤道 $Z=S^1$，$H_b^1$ 只有从 $H^0(Z)$ 来的一维，代表可取 $\chi(x)dx/x$。$H_b^2$ 则有两维：一维来自普通面积形式，另一维的余留是赤道上的非零周期一形式。虽然普通球面上所有闭一形式都恰当，赤道上的周期仍可进入整个球面的 $b$ 二形式数据。

## 17.2　周期对得上，就沿圆周切开

现在只在奇异层 $Z$ 上考虑闭形式对 $(\alpha,\beta)$，其中 $\alpha\wedge\beta^{n-1}$ 处处非零。这里选定法坐标后的 $\alpha,\beta$ 分别来自上一章的 $\alpha_0,\beta_0$。定义 $R$ 由 $\alpha(R)=1$、$\iota_R\beta=0$ 确定。其流保持这两形式，因为 $\mathcal L_R\alpha=d(\alpha(R))+\iota_R d\alpha=0$，同理 $\mathcal L_R\beta=0$。

**定理 17.2（整数余留周期的映射环面）。** 设 $Z$ 紧连通无边界。若 $\int_c\alpha\in\mathbb Z$ 对每条分段光滑闭曲线 $c$ 成立，则存在一个光滑满射 $\vartheta:Z\to\mathbb R/\mathbb Z$，使 $\vartheta^*d\theta=\alpha$。对 $F=\vartheta^{-1}(0)$，$Z$ 微分同胚于 $R$ 的时间一映射 $\psi:F\to F$ 的映射环面；$\psi$ 保持 $F$ 上的辛形式 $\beta|_F$。这里 $F$ 不必连通。

**证明。** 固定 $z_0\in Z$，定义 $\vartheta(z)=\int_{z_0}^z\alpha\bmod\mathbb Z$。换路只增减一个整数，且在小坐标球内闭一形式有原函数，所以这个定义光滑，微分为 $\alpha$。$\alpha$ 不为零使映射在每一点的微分都满秩，因而其像是开集；像又因紧性而闭，圆周连通，故像是整个圆周。于是 $F$ 是紧的余维一子流形，切空间等于 $\ker\alpha$，$\beta|_F$ 辛。

紧性使 $R$ 的流 $\varphi_s$ 对所有实时间存在。由 $\alpha(R)=1$，$\vartheta(\varphi_s(z))=\vartheta(z)+s\bmod\mathbb Z$，故 $\varphi_1$ 将 $F$ 送回自己，记作 $\psi$。映射 $(a,s)\mapsto\varphi_s(a)$ 在 $(a,1)\sim(\psi(a),0)$ 的粘合下良定。给 $z$ 选 $\vartheta(z)$ 的实提升 $s$，反向用 $(\varphi_{-s}(z),s)$；换提升 $s+j$ 得等价代表，因为两版本的纤维点相差 $\psi^{-j}$。局部可光滑选提升，故这个对应是微分同胚。$\varphi_s$ 保持 $\beta$，故时间一返回保持叶内辛形式。$\square$

若全部周期落在 $T\mathbb Z$、$T>0$，亦可把 $\alpha$ 除以 $T$ 再用此构造，原归一场的返回时间随之变为 $T$。这个结果只讨论给定的 $\alpha$ 能否直接作圆周投影的微分，没有断言每个闭而不为零的一形式都具有整数周期。

**例 17.2。** 若 $\psi$ 是紧辛流形 $(F,\sigma)$ 的辛微分同胚，在其映射环面上，时间的 $d\theta$ 与沿乘积各层取定的 $\sigma$ 粘成一对 $(\alpha,\beta)$：$\psi^*\sigma=\sigma$ 正是接缝一致性的条件。再取乘积小区间和法变量 $x$，用 $(dx/x)\wedge\alpha+\beta$ 即得到一个以该映射环面为奇异层的 $b$ 辛模型。这是从已知返回映射构造邻域，不需要先给一个全局紧的对数辛流形。

## 17.3　共同周期消失时，叶仍可以定义

令 $Z=\mathbb R^3/\mathbb Z^3$，记 $\theta_1,\theta_2,\theta_3$ 为模一角，取
$$
\alpha=d\theta_1+\lambda\,d\theta_2,\qquad
\beta=d\theta_2\wedge d\theta_3,\qquad \lambda\in\mathbb R\setminus\mathbb Q .
\tag{17.4}
$$
二者闭，且 $\alpha\wedge\beta=d\theta_1\wedge d\theta_2\wedge d\theta_3$。所以它们仍可作一个 $b$ 辛领圈的零层数据。叶的两个切方向是 $-\lambda\partial_{\theta_1}+\partial_{\theta_2}$、$\partial_{\theta_3}$，故叶包含一条第一、二坐标构成的无理斜率直线与任意第三坐标。无理转动的整数步稠密：把足够多的 $j\lambda\bmod1$ 放入有限个短区间，总能找到两点之差取模后距零不足任意给定 $\delta>0$，并且不等于零。选择步的正负，反复加这个小正步到首次越过所需角度，可在误差 $\delta$ 内逼近任何角；每一步仍是整数个 $\lambda$。因此当第二坐标固定时，第一坐标可任意逼近，叶在整个 $Z$ 稠密。

若想把（17.4）的 $\alpha$ 乘一个非零常数变成圆的微分，两个坐标圈的周期会要求这个常数和它乘 $\lambda$ 同为整数，不可能。这里的区别不是余留有没有零点，而是周期群能否离散地装进一个圆周。$Z$ 本身仍是环面，当然有**别的**映射到圆的方式；稠密叶不可能成为这些映射的闭纤维。

## 17.4　习题

<div data-mb-exercise="ch17-ex01">

**1.** 在二维单位环面取 $\pi=\sin(2\pi x)\partial_x\wedge\partial_y$。找出全部奇异圈并以局部法坐标计算两份余留；求 $H_b^2$ 的维数，并判断该 $b$ 辛二形式是否可能恰当。

</div>

<div data-mb-exercise="ch17-ex02">

**2.** 在球面的赤道领圈取普通定向 $dx\wedge d\theta$，角度模 $1$。设 $S_0,S_1$ 由同一领圈上的 $\chi_0,\chi_1$ 构造，$\chi_1-\chi_0$ 是支撑在 $0<x<\epsilon$ 的非零非负光滑隆起。比较 $S_0(d\theta)$ 与 $S_1(d\theta)$ 的余留，证明其差作为普通二形式并非恰当。

</div>

<div data-mb-exercise="ch17-ex03">

**3.** 在 $T^3$ 上设 $\alpha=m\,d\theta_1$、$\beta=d\theta_2\wedge d\theta_3$，$m\ge2$ 为整数。求一个投影 $\vartheta$、$R$、$F$ 的连通分支数和时间一在这些分支上的置换。为什么 $Z$ 连通却不能推出 $F$ 连通？

</div>

<div data-mb-exercise="ch17-ex04">

**4.** 在式（17.4）中依次令 $\lambda=p/q$（互素整数 $p,q$ 且 $q>0$）、$\lambda=\sqrt2$，求或证明不存在使 $c\alpha$ 成为圆周微分的 $c>0$。在有理情形给出一个具体的圆周投影，比较两种情形的叶是否闭合。

</div>

<div data-mb-exercise="ch17-ex05">

**5.** 若某个连通紧的余定向奇异层 $Z$ 满足 $H^1_{\rm dR}(Z)=0$，证明它不可能是对数辛奇异层的一个无边界分支。这个论证是否排除 $n=1$ 时的圆周奇异层？

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
