# 第三十三章　正维零处怎样贡献最高 Chern 类

射影平面上的一个线性自同构可以固定整条线，并在别处再固定一点。上一章的 Koszul 计算能区分多余方程，仍没有回答这条线应当给交叉类贡献多少。本章不把直线硬说成若干个点，而是吹起零概形，让所有方程的公共消失部分变成一个除子，再沿例外纤维推回。留下的额外 Chern 类就在真正的固定分量上计算。

## 33.1　吹起把公共消失因子变成一条线丛

设 $X$ 为光滑不可约代数簇，$E$ 是秩 $r$ 的向量丛，截面 $s$ 的零概形为 $Z$。先设 $Z$ 非空，是纯余维 $c\ge1$ 的正则闭嵌入 $i:Z\hookrightarrow X$。用 $N=N_{Z/X}$ 表示法丛，用 $F=E|_Z/N$ 表示上一章 (32.2) 给出的超额丛。这个法丛映入 $E$ 的方式来自截面的一阶部分，也就是评价 $E^\vee|_Z\to\mathcal I/\mathcal I^2$ 的对偶。仅有约化支撑光滑，并不能代替零概形自身是正则闭嵌入的假设。

**定理 33.1（正则零概形的超额公式）。** 有 Chow 群等式
$$
 c_r(E)\cap[X]=i_*\bigl(c_{r-c}(F)\cap[Z]\bigr).
\tag{33.1}
$$
若 $Z$ 由若干相互不交、余维可能不同的正则闭嵌入分量构成，右边对这些分量分别计算并相加。

**证明。** 令 $\pi:\widetilde X=\operatorname{Bl}_Z X\to X$。其例外 Cartier 除子 $D$ 满足 $\mathcal I\mathcal O_{\widetilde X}=\mathcal O_{\widetilde X}(-D)$。这个理想由拉回评价映射生成，故 $\pi^*E^\vee\twoheadrightarrow\mathcal O(-D)$ 是满射。对偶后得到
$$
 0\longrightarrow\mathcal O(D)\longrightarrow\pi^*E\longrightarrow R\longrightarrow0
$$
的向量丛短正合列，$R$ 的秩为 $r-1$。由总 Chern 类的乘法，最高项为
$$
 c_r(\pi^*E)\cap[\widetilde X]
 =j_*\bigl(c_{r-1}(R|_D)\cap[D]\bigr),\qquad j:D\hookrightarrow\widetilde X.
$$
这里一次类 $c_1(\mathcal O(D))$ 截出 $D$，再用投影公式即可。

依[第二十八章](28_exceptional_powers_and_segre_pushforwards.md)，在子线约定下 $p:D=\mathbf P_{\rm lin}(N)\to Z$，$\mathcal O(D)|_D=L=\mathcal O_D(-1)$。满射限制到 $D$ 时，是 $p^*(E^\vee|_Z)\twoheadrightarrow p^*(\mathcal I/\mathcal I^2)\twoheadrightarrow L^\vee$：后一箭头是法丛射影化的重言商。这也可直接从 Rees 代数的次数一生成元看出，模去 $\mathcal I$ 后得到 $\bigoplus_{d\ge0}\mathcal I^d/\mathcal I^{d+1}=\operatorname{Sym}(\mathcal I/\mathcal I^2)$。故上述短正合列在 $D$ 上除掉的子线正是 $L\subset p^*N$。于是
$$
 0\longrightarrow p^*N/L\longrightarrow R|_D\longrightarrow p^*F\longrightarrow0.
$$
两端的秩分别为 $c-1,r-c$，所以最高 Chern 类是 $c_{c-1}(p^*N/L)\,p^*c_{r-c}(F)$。若 $\xi=c_1(L^\vee)$，则 $c(p^*N/L)=c(p^*N)/(1-\xi)$；次数 $c-1$ 的最高 $\xi$ 项是 $\xi^{c-1}$，系数为一。其余含 $\xi$ 的幂次都小于纤维维数 $c-1$，故推前为零。由射影丛公式，
$$
 p_*\bigl(c_{c-1}(p^*N/L)\cap[D]\bigr)=[Z].
$$
用 $\pi j=ip$ 及投影公式推回，右边就是 (33.1)。左边推回等于 $c_r(E)\cap[X]$，因为 $\pi$ 在非空开补上是同构，$\pi_*[\widetilde X]=[X]$。对相互不交的分量，例外除子按这些分量分解，各自代入其余维即可。$\square$

若 $c=r$，超额丛秩零且 $c_0=1$，恢复最高 Chern 类等于零概形循环的情形。若 $Z=X$，截面是零截面，取 $N=0,F=E$ 后 (33.1) 是恒等式，不使用上面的吹起。公式只处理上述正则零概形，未把非正则情况的一般法锥替换成法丛。

## 33.2　半单变换的固定直线并不是「无限重数」

设 $A\in\operatorname{GL}(V)$ 在代数闭域上可对角化，$V=\bigoplus_\lambda V_\lambda$。令 $P=\mathbf P(V)$。由[第三十一章](31_jordan_fixed_point_schemes_and_local_lengths.md)的坐标环，固定概形是互不相交的约化线性子空间 $Z_\lambda=\mathbf P(V_\lambda)$ 的并。沿 $(\operatorname{id},\phi_A)$ 拉回第三十章的对角线截面；在每个 $Z_\lambda$ 上，其向量丛识别为 $\operatorname{Hom}(S,V/S)=T_P|_{Z_\lambda}$。取代表 $v\in V_\lambda$，由在坐标图归一第一项，$\phi_A$ 对 $\operatorname{Hom}(S,V_\mu)$ 的切向作用是乘 $\mu/\lambda$，对 $T_{Z_\lambda}=\operatorname{Hom}(S,V_\lambda/S)$ 的作用是恒等。截面的线性项是 $\operatorname{id}-d\phi_A$，在所有 $\mu\ne\lambda$ 的法方向上是非零标量，在切方向上为零。因此超额丛是 $T_{Z_\lambda}$，不是这些法方向的和。

写 $d_\lambda=\dim V_\lambda$，$h_\lambda$ 是 $Z_\lambda$ 的超平面类。由 $0\to\mathcal O\to\mathcal O(1)^{\oplus d_\lambda}\to T_{Z_\lambda}\to0$，其最高 Chern 类为
$$
 c_{d_\lambda-1}(T_{Z_\lambda})=d_\lambda h_\lambda^{\,d_\lambda-1}.
$$
所以这个分量给零循环的次数是 $d_\lambda$，总和是 $\dim V$。例如 $\operatorname{diag}(2,2,5)$ 的固定直线贡献二，固定点贡献一。前者不是两个可见点，而是该直线的 Euler 类给出的次数；只有固定概形恰为零维时，才可把整份次数当成有限重合长度。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 在 $\mathbf P^3$ 上取 $E=\mathcal O(1)^{\oplus3}$ 与 $s=(X_0,X_1,0)$。求零概形、法丛、超额丛及右侧零循环的次数，再直接算 $c_3(E)$ 核对。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 在 $\mathbf P^3$ 上取 $E=\mathcal O(1)\oplus\mathcal O(1)\oplus\mathcal O(2)$，$s=(X_0,0,X_0X_1)$。写出平面的法丛嵌入，显式识别超额丛并给出其最高 Chern 次数。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 在 $\mathbb C$ 上取一个半单矩阵，其三个特征空间维数为 $2,3,1$。写出射影固定概形的全部分量、各自余维与超额丛，求三份次数并相加。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 对 $P=\mathbf P^n$，解释 $N_{\Delta/(P\times P)}\simeq T_P$，用零截面的情形算对角线限制到自身所得的最高类；再在 $\operatorname{CH}^*(P\times P)$ 中把 $[\Delta]$ 平方检验总次数。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 对 $A=J_2(2)\oplus J_1(2)$，用长块图证明固定概形在长块端点处不是射影平面里的正则闭嵌入。解释为什么不能直接把约化固定直线当成 (33.1) 中的 $Z$，并说明相应的最高 Chern 类次数仍可怎样算出。

</div>
