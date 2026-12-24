# 第二十七章　严格接触提升与圆纤维的周期障碍

把上一章的作用函数当成一个新的坐标位移，就能把辛变换提升到多一维的接触空间。若这个新坐标取实数，位移必须是一支全局实原函数；若坐标绕成圆，只需要每次沿闭路积出的差值能被圆周长吸收。这给出一个能直接计算的存在性判据，也提醒我们：辛变换保住二形式，并不等于它总能保住选定的接触一形式。

## 27.1　加一个坐标，把原函数变成位移

令 $(M,\omega=d\lambda)$ 为连通恰当辛流形。取总空间 $Y=M\times\mathbb R_z$，在其中把 $\lambda$ 理解为从 $M$ 拉回，并令
$$
\alpha=dz-\lambda .
$$
由于 $d\alpha=-\omega$，有 $\alpha\wedge(d\alpha)^n=(-1)^n dz\wedge\omega^n$，在每点非零，故 $\alpha$ 是接触形式。Reeb 向量场由 $\alpha(R)=1$ 和 $\iota_R d\alpha=0$ 刻画，此处为 $\partial_z$。若微分同胚 $F$ 精确保留 $\alpha$，称它为**严格接触变换**。

**定理 27.1（实纤维上的严格提升）。** 给定辛微分同胚 $\phi:M\to M$。存在覆盖 $\phi$ 的严格接触变换，当且仅当
$$
\phi^*\lambda-\lambda=dA
\tag{27.1}
$$
有全局实值解。所有提升形如 $F(x,z)=(\phi(x),z+A(x))$，其中 $A$ 的选择只差一个常数。对于紧支撑 Hamilton 端点，可用[第二十六章](26_compact_hamiltonian_action_and_calabi_homomorphism.md)的紧支撑作用 $a_\phi$ 规范化。

**证明。** 严格接触变换保持决定 Reeb 场的两个条件；由唯一性，它保 Reeb 场，故与垂直平移交换。于是它若覆盖 $\phi$，在每条纤维上就是 $z\mapsto z+A(x)$，其中 $A$ 可由 $z=0$ 的像光滑读取。拉回得 $F^*\alpha=dz+dA-\phi^*\lambda$，所以严格性恰是（27.1）。反过来给定解，所写的 $F$ 连同用 $\phi^{-1}$ 和相反位移构成的逆都光滑，且直接满足拉回等式。两个实原函数的差为常数。若取规范化的 $a_\phi$，上一章的合成式使提升尊重群乘法；它在底变换支撑之外固定整条纤维，但不需要在总空间上具有紧支撑。

**推论 27.2（Hamilton 路径的严格流）。** 沿用 $\iota_{X_{H_t}}\omega=dH_t$，对应的严格提升流由
$$
\widetilde X_t=X_{H_t}+\bigl(\lambda(X_{H_t})+H_t\bigr)\partial_z
\tag{27.2}
$$
生成，且 $\alpha(\widetilde X_t)=H_t$。这里的垂直速度沿真实的底轨道积分，就给出端点位移 $a_\phi$。

**证明。** 由式（27.2），$\iota_{\widetilde X_t}d\alpha=-dH_t$。于是 Cartan 公式给 $\mathcal L_{\widetilde X_t}\alpha=dH_t-dH_t=0$，故流严格保形式。底坐标解原 Hamilton 方程，垂直坐标的增量便是（26.1）。这也直接核对了作用函数中 $H_t$ 前的正号。接触化的一般构造可对照 [接触化与 Legendrian 提升的原文](https://link.springer.com/article/10.1007/s11784-022-00964-7)；若采用 $dz+\lambda$，相应的竖直坐标需换号。

## 27.2　圆纤维只记住模周长的作用

取圆长 $L>0$，将上面的实纤维改成 $\mathbb R/L\mathbb Z$。符号 $dz$ 现在表示实线上 $dz$ 下降得到的全局闭一形式，绕正向一圈积分为 $L$。 $\alpha=dz-\lambda$ 的局部接触性和 Reeb 场不变。

**定理 27.3（圆纤维的周期判据）。** $\phi$ 在此圆接触化上有严格提升，恰当且仅当所有分段光滑闭路 $\gamma$ 都满足
$$
\int_\gamma(\phi^*\lambda-\lambda)\ \in L\mathbb Z .
\tag{27.3}
$$
在这种情况下，提升的位移 $A$ 为到 $\mathbb R/L\mathbb Z$ 的光滑映射，两种提升只差一个常数圆平移。

**证明。** 与前面一样，由保持 Reeb 场知 $F(x,z)=(\phi(x),z+A(x))$，但这里位移在圆上。令 $\eta=\phi^*\lambda-\lambda$，严格性等价于 $A^*dz=\eta$。若已有 $A$，其沿闭路的像绕圆整数圈，故积分是 $L$ 的整数倍。

反过来，$\eta$ 因 $\phi$ 保辛而闭。固定基点 $x_0$，从 $x_0$ 到 $x$ 取任意分段光滑路，置 $A(x)=[\int_{x_0}^x\eta]\bmod L$。两路径的差是闭路，（27.3）使结果与路径无关。小坐标球上闭一形式有原函数，$A$ 在那里就是局部原函数模 $L$ 加一常数，所以光滑且拉回圆一形式正好为 $\eta$。两解相减的局部导数都为零，连通性使差值是全局常量。这个证明也表明，实纤维情形相当于要求闭路积分全部严格为零。

**例 27.4（常数动量平移）。** 在 $\theta$ 周期 $2\pi$ 的余切圆柱上，取 $\lambda=-p\,d\theta$。辛变换 $\phi_c(\theta,p)=(\theta,p+c)$ 有 $\eta=-c\,d\theta$。若 $c\ne0$，闭路积分 $-2\pi c$ 非零，故没有实纤维上的严格提升；当 $2\pi c\in L\mathbb Z$，圆纤维上则可用
$$
F(\theta,p,z)=(\theta,p+c,z-c\theta\bmod L).
$$
条件正好确保 $\theta$ 换一个周期后，写出的位移仍是同一个圆点。

## 27.3　同一个判据也能提升 Lagrange 图

若 $i:K\to M$ 是连通的 Lagrange 浸入，即 $K$ 为 $n$ 维且 $i^*\omega=0$，则 $i^*\lambda$ 为闭一形式。图式提升 $x\mapsto(i(x),z(x))$ 拉回接触形式为 $dz-i^*\lambda$，故它成为 Legendrian 浸入恰当且仅当 $dz=i^*\lambda$（圆纤维时写作 $z^*dz=i^*\lambda$）。于是实纤维需要 $i^*\lambda$ 恰当，圆纤维需要其全部周期属于 $L\mathbb Z$，证明与上节的路径积分相同。这里保证的是浸入；若投影原先有重合点，提升是否嵌入还要检查这些点的高度，并不从周期条件自动得到。

## 习题

<div data-mb-exercise="ch27-ex01">

令例 27.4 的 $c=L/(2\pi)$。写出圆纤维上的严格提升，求它连做三次后的端点映射；直接验证底空间的三倍动量平移仍没有实纤维严格提升。

</div>

<div data-mb-exercise="ch27-ex02">

在余切圆柱上取 Lagrange 图 $p=b+\cos\theta$。分别求实纤维与长 $L$ 圆纤维中 Legendrian 图存在的条件，并在可行时给出高度函数。

</div>

<div data-mb-exercise="ch27-ex03">

设严格接触变换在底空间是恒等。证明在实纤维和圆纤维上，所有这类变换恰是常量垂直平移；这些平移和任何严格提升都交换。

</div>

<div data-mb-exercise="ch27-ex04">

若改用原始一形式 $\lambda'=\lambda+dG$，找出两个接触化之间的严格同构，再写出经过该同构搬运之后的提升位移。验证与作用函数的端点规范变化一致。

</div>

<div data-mb-exercise="ch27-ex05">

设原 Hamilton 流在整个时间内固定一点 $x_0$，且 $H_t(x_0)$ 不必为零。求其规范化严格提升在该点纤维上的时间一位移，并说明这为何可能在实线上看得见、在圆纤维上却看不见。

</div>
