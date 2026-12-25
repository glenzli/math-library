# 第四十九章　从 Casimir 算出一般 Weyl 特征标

给定 $\mathfrak{sp}_4(\mathbb C)$ 的两个最高权标签，例如标签同为 $1$，两条简单根链各有两个位置。怎样从这两个标签算出整个模的维数 $16$？[第二十章](20_type_a_weyl_character_and_dimension.md)在 $A$ 型用对角酉矩阵的积分读出了全部权重数。本章从任意复半单李代数中的一对根算子出发，先比较它们在相邻权空间上的复合的迹，再让所有权重数满足同一个方程。最高权给出首项，方程和 Weyl 反射共同决定其余项。

## 49.1 先把反射的符号合到一个分母

沿用[第四十八章](48_semisimple_highest_weights_and_weyl_complete_reducibility.md)的有限维复半单李代数 $\mathfrak g$、Cartan 子代数 $\mathfrak h$、正根 $R^+$、整权格 $P$、支配整权 $P^+$ 和 Killing 对偶内积 $(\ ,\ )$。任给 $\alpha\in R^+$，写 $h_\alpha=2T_\alpha/(\alpha,\alpha)$，其中 $T_\alpha$ 是 $\alpha$ 在 Killing 形式下的对偶元，故 $\mu(h_\alpha)=2(\mu,\alpha)/(\alpha,\alpha)$。记 $\|\mu\|^2=(\mu,\mu)$，并在实权空间 $\mathfrak h_{\mathbb R}^*$ 中使用这个正定范数。称 $\eta$ 正则，如果 $(\eta,\alpha)\ne0$ 对所有根 $\alpha$ 成立。正则且支配的权满足 $\eta(h_i)>0$ 对所有简单余根 $h_i$ 成立。

**外部输入（Weyl 室）。** 在约化根系的实权空间中，根反射超平面的补集的连通分支称为 Weyl 室。Weyl 群在这些室上单传递，即把任一室送到任一指定的室恰有一个群元素。故任一正则权的轨道有唯一正则支配代表，而且其稳定子是平凡群。确实，映射一个正则点到正则支配点的群元素必须把前者所在的室映到支配室。这是第四十八章引入的根结构的一个补充，只用于正则权。[Etingof 的 MIT 18.755 讲义，2024 年，命题 22.15](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=122)

在 $\mathbb Z[P]$ 中以符号 $e^\mu$ 为基，乘法定义为 $e^\mu e^\nu=e^{\mu+\nu}$。每个元素都是有限和。基本权给出 $P$ 的一组整基，故这与在各基本权变量中取 Laurent 多项式相同。对有限维模 $V$ 写
$$
\operatorname{ch}V=\sum_{\mu\in P}\dim(V_\mu)e^\mu .
$$
其中 $V_\mu$ 是权 $\mu$ 的空间。取 $V=L(\lambda)$ 时，写 $\chi_\lambda=\operatorname{ch}L(\lambda)$，重数记为 $m_\lambda(\mu)$，缺失的权的重数为零。由命题 48.2，$\chi_\lambda$ 在 $W$ 下不变，这里 $w(e^\mu)=e^{w\mu}$。

令 $\varepsilon(w)=\det(w|_{\mathfrak h_{\mathbb R}^*})$。一个元素 $f$ 若满足 $w(f)=\varepsilon(w)f$，便称为交错的。用
$$
\rho=\tfrac12\sum_{\alpha\in R^+}\alpha,\qquad
D=e^\rho\prod_{\alpha\in R^+}(1-e^{-\alpha}),\qquad
A_\eta=\sum_{w\in W}\varepsilon(w)e^{w\eta}
$$
分别表示正根半和、Weyl 分母及权 $\eta\in P$ 的交错和。这里 $\rho\in P$。事实上，简单反射 $s_i$ 把 $\alpha_i$ 送到 $-\alpha_i$，而另一条正根在某个 $j\ne i$ 的简单根坐标上为正，反射只改动第 $i$ 个坐标，故其像仍是正根。因此 $s_i$ 置换除 $\alpha_i$ 外的正根，$s_i\rho=\rho-\alpha_i$，即 $\rho(h_i)=1$。同样，
$$
s_i(D)=e^{\rho-\alpha_i}(1-e^{\alpha_i})
              \prod_{\alpha\in R^+\setminus\{\alpha_i\}}(1-e^{-\alpha})=-D .
$$
因简单反射生成 $W$，$D$ 交错。$A_\eta$ 也交错，直接在求和中换元即得。

**引理 49.1（Weyl 分母恒等式）。** $D=A_\rho$。

**证明。** 一个交错元素中，非正则权的系数为零，因为固定这个权的根反射行列式为 $-1$。对任一非零系数的权，可用 $W$ 把它送至正则支配权 $\eta$，其系数仍非零。对 $D$ 来说，所有出现的权都在 $\rho-Q_+$ 中，其中 $Q_+$ 是简单根的非负整数锥，所以 $u=\eta-\rho\in-Q_+$。正则支配整权满足 $\eta(h_i)\ge1$，故 $u$ 支配。若 $u=-\sum_i n_i\alpha_i$，$n_i\ge0$，则
$$
\|u\|^2=-\sum_i n_i(u,\alpha_i)\le0 .
$$
正定性给 $u=0$。因此只有 $\rho$ 的轨道可能出现。展开乘积，$e^\rho$ 的系数为 $1$，因为非空的正根之和无法为零。$\rho$ 正则，轨道中每项的系数由交错性唯一决定，即 $D=A_\rho$。

## 49.2 相邻权空间的迹如何相减

固定 $\lambda\in P^+$、$V=L(\lambda)$，略去 $m_\lambda(\mu)$ 的下标。命题 48.4 给出中心 Casimir 算子 $\Omega$ 及其标量 $c_\lambda=(\lambda,\lambda+2\rho)$。每条正根取对偶根向量 $E_\alpha,F_\alpha$，使 $B(E_\alpha,F_\alpha)=1$，所以 $[E_\alpha,F_\alpha]=T_\alpha$。令
$$
t_\alpha(\mu)=\operatorname{tr}\big(F_\alpha E_\alpha|_{V_\mu}\big).
$$
$E_\alpha:V_\mu\to V_{\mu+\alpha}$ 而 $F_\alpha:V_{\mu+\alpha}\to V_\mu$。对有限维空间间的一对映射，两个反向复合的迹相同，这是逐项交换求和次序的矩阵等式，也适用于有一个空间为零。于是
$$
\begin{aligned}
t_\alpha(\mu)
 &=\operatorname{tr}\big(E_\alpha F_\alpha|_{V_{\mu+\alpha}}\big)\\
 &=t_\alpha(\mu+\alpha)+(\mu+\alpha,\alpha)m(\mu+\alpha).
\end{aligned}
$$
反复沿 $\alpha$ 向上，最终越过有限权集。另一方面，把 $\Omega$ 的每对根项写成 $2F_\alpha E_\alpha+T_\alpha$，在 $V_\mu$ 取迹，便得到下列逐权等式。

**命题 49.2（Freudenthal 重数递推）。** 对每个 $\mu\in P$，
$$
\big(\|\lambda+\rho\|^2-\|\mu+\rho\|^2\big)m(\mu)
  =2\sum_{\alpha\in R^+}\sum_{k\ge1}(\mu+k\alpha,\alpha)m(\mu+k\alpha).
$$
右边只有有限个非零项。

**证明。** 上面的迹差等式给 $t_\alpha(\mu)=\sum_{k\ge1}(\mu+k\alpha,\alpha)m(\mu+k\alpha)$。Casimir 的 Cartan 项与交换子 $\sum_{\alpha>0}T_\alpha$ 在 $V_\mu$ 上分别给出标量 $\|\mu\|^2$ 与 $(\mu,2\rho)$。所以 $(c_\lambda-(\mu,\mu+2\rho))m(\mu)=2\sum_{\alpha>0}t_\alpha(\mu)$，这恰是所述等式。若 $\mu$ 支配、$\mu<\lambda$，左边的括号严格为正，因为
$$
\|\lambda+\rho\|^2-\|\mu+\rho\|^2=(\lambda-\mu,\lambda+\mu+2\rho)>0 .
$$
这里 $\lambda-\mu$ 是非零的简单根非负和，而后一向量与每个简单根的内积严格为正。这个除法条件不能直接省去，例如在 $\mu=\lambda$ 处两边都是零。

为了同时处理所有权，将系数环扩到 $\mathbb C[P]$。对实权 $u$ 定义 $\partial_u(e^\mu)=(u,\mu)e^\mu$，线性延拓。由 $(u,\mu+\nu)=(u,\mu)+(u,\nu)$ 得到乘积法则。取实权空间的一组正交归一基 $(u_j)$，定义
$$
\mathcal L=\sum_j\partial_{u_j}^2,\qquad
\mathcal L(e^\mu)=\|\mu\|^2e^\mu,\qquad
\Theta_\alpha=\sum_\mu t_\alpha(\mu)e^\mu.
$$
迹差等式按 $e^\mu$ 汇总，成为 $(1-e^{-\alpha})\Theta_\alpha=e^{-\alpha}\partial_\alpha\chi_\lambda$。Casimir 取迹的等式汇总后为
$$
c_\lambda\chi_\lambda=\mathcal L\chi_\lambda+
             2\partial_\rho\chi_\lambda+2\sum_{\alpha\in R^+}\Theta_\alpha .
$$
乘上 $D$ 后，每个 $\Theta_\alpha$ 都可以消去。具体地，令 $D_\alpha=e^\rho\prod_{\beta\in R^+\setminus\{\alpha\}}(1-e^{-\beta})$。对 $D$ 施加一次 $\partial_u$ 得
$$
\partial_u D=(u,\rho)D+\sum_{\alpha\in R^+}(u,\alpha)e^{-\alpha}D_\alpha .
$$
用正交归一基缩并第一阶项，再用迹差关系和 $(1-e^{-\alpha})D_\alpha=D$，得到
$$
\sum_j(\partial_{u_j}D)(\partial_{u_j}\chi_\lambda)
  =D\partial_\rho\chi_\lambda+
         \sum_{\alpha\in R^+} e^{-\alpha}D_\alpha\partial_\alpha\chi_\lambda
  =D\Big(\partial_\rho\chi_\lambda+\sum_{\alpha\in R^+}\Theta_\alpha\Big).
$$
引理 49.1 又给 $\mathcal L D=\|\rho\|^2D$，因为 $W$ 保持内积。于是对 $D\chi_\lambda$ 用二阶乘积法则，得到
$$
\mathcal L(D\chi_\lambda)
 =(\|\rho\|^2+c_\lambda)D\chi_\lambda
 =\|\lambda+\rho\|^2D\chi_\lambda.
$$
这条等式把逐权的迹差转化为一个要求：$D\chi_\lambda$ 中能出现的权具有同一个范数。

## 49.3 最高权和等范数条件锁定分子

**定理 49.3（Weyl 特征标公式）。** 对每个 $\lambda\in P^+$，在 $\mathbb Z[P]$ 中有
$$
D\chi_\lambda=A_{\lambda+\rho},
\qquad\text{因而}\qquad
\chi_\lambda=\frac{\sum_{w\in W}\varepsilon(w)e^{w(\lambda+\rho)}}
                 {e^\rho\prod_{\alpha\in R^+}(1-e^{-\alpha})}.
$$
商可先理解为分式域中的表达式，等式保证它是有限的 Laurent 多项式。

**证明。** $D\chi_\lambda$ 交错，出现在其中的权都形如 $\lambda+\rho-\beta$，$\beta\in Q_+$。其中 $e^{\lambda+\rho}$ 系数为一，由两个因子的最高项相乘得到。令 $\nu=\lambda+\rho$。交错性排除非正则权，并使每个非零系数的轨道有一个仍在支撑中的正则支配代表 $\eta$。于是 $\nu-\eta\in Q_+$。若 $\nu-\eta\ne0$，则
$$
\|\nu\|^2-\|\eta\|^2=(\nu-\eta,\nu+\eta)>0,
$$
因为 $\nu,\eta$ 与每个简单根的内积均严格为正。这与上一节的等范数条件矛盾，故只有 $\nu$ 的轨道能够出现。$\nu$ 正则，它的系数为一，所以交错性使整个分子等于 $A_\nu$。

**推论 49.4（Kostant 权重数公式）。** 对 $\beta\in Q_+$，令 $p(\beta)$ 为满足 $\sum_{\alpha\in R^+}n_\alpha\alpha=\beta$ 的非负整数元组 $(n_\alpha)_{\alpha\in R^+}$ 的个数，并令 $p(\beta)=0$ 当 $\beta\notin Q_+$。则
$$
m_\lambda(\mu)=\sum_{w\in W}\varepsilon(w)\,
             p\big(w(\lambda+\rho)-\rho-\mu\big).
$$

**证明。** 由定理 49.3 的支撑结论，$e^{-\lambda}\chi_\lambda$ 和 $e^{-\lambda-\rho}A_{\lambda+\rho}$ 都是 $e^{-\alpha_i}$ 的多项式。令 $z_i=e^{-\alpha_i}$，在 $\mathbb Z[[z_1,\ldots,z_r]]$ 中将每个 $(1-e^{-\alpha})^{-1}$ 展开为 $\sum_{n\ge0}e^{-n\alpha}$。对于给定 $\beta$，每个满足条件的元组中 $\sum n_\alpha$ 至多等于 $\beta$ 的简单根系数之和，故该系数的取值只涉及有限项。乘上分子后比较 $e^\mu$ 系数得到公式。若 $\mu\notin\lambda-Q_+$，左边为零，每个 $p$ 项也为零，因为 $w(\lambda+\rho)-\rho$ 本已在 $\lambda-Q_+$ 中。[第四十章](40_type_a_kostant_weight_multiplicity_formula.md)进一步示范了 $A_2$ 中怎样把正根分拆化为一个整数区间的计数。

## 49.4 让所有指数变量同时趋向一

**定理 49.5（Weyl 维数公式）。** 对每个 $\lambda\in P^+$，
$$
\dim L(\lambda)=\prod_{\alpha\in R^+}
            \frac{(\lambda+\rho,\alpha)}{(\rho,\alpha)}
        =\prod_{\alpha\in R^+}
            \frac{(\lambda+\rho)(h_\alpha)}{\rho(h_\alpha)} .
$$

**证明。** 对任意实权 $\eta$ 和实权空间中的 $x$，将交错指数和中的 $e^\xi$ 评价为 $\exp(t(\xi,x))$。第 $k$ 次的系数为多项式
$$
a_k(\eta,x)=\frac1{k!}\sum_{w\in W}\varepsilon(w)(w\eta,x)^k ,
$$
关于 $\eta$ 和 $x$ 各齐次 $k$ 次。因为 $W$ 保持内积，在任一变量施加 $v\in W$，更换求和指标便使系数乘上 $\varepsilon(v)$。因此对于每条根，$a_k$ 在任一变量的反射超平面上恒为零。一个多项式如果在某个线性超平面上恒为零，就被它的线性方程整除，这可由将该方程选作第一坐标后查看常数项得到。约化根系的不同正根不成比例，所以 $\prod_{\alpha\in R^+}(\alpha,x)$ 整除 $a_k$；同样 $\prod_{\alpha\in R^+}(\alpha,\eta)$ 也整除它。两个变量组的因子互不成比例，故它们的乘积整除 $a_k$。

令 $N=|R^+|$。由次数可知 $a_k=0$ 当 $k<N$，而 $a_N(\eta,x)=C\prod_{\alpha\in R^+}(\alpha,\eta)\prod_{\alpha\in R^+}(\alpha,x)$，其中 $C$ 与 $\eta,x$ 都无关。为求 $C$，取 $\eta=\rho$。由引理 49.1，评价 $A_\rho$ 等于评价 $D$，
$$
\exp(t(\rho,x))\prod_{\alpha\in R^+}(1-\exp(-t(\alpha,x))).
$$
每个乘积因子的首阶项是 $t(\alpha,x)$，故 $t^N$ 的系数为 $\prod_{\alpha\in R^+}(\alpha,x)$。于是 $C=\big(\prod_{\alpha\in R^+}(\alpha,\rho)\big)^{-1}$。取任一正则 $x$，定理 49.3 的分子与分母可同时除以 $t^N$ 再取 $t\to0$。其比趋向 $\prod_{\alpha>0}(\lambda+\rho,\alpha)/(\rho,\alpha)$。而 $\chi_\lambda$ 是有限和，评价在 $t=0$ 时等于各权的重数之和，也就是维数。将每个比的分子、分母同乘 $2/(\alpha,\alpha)$，得到余根形式。

若 $\mathfrak g=0$，权格只有 $0$，$W$ 是平凡群，正根集为空。于是 $D=A_\rho=\chi_0=1$，迹递推是 $0=0$，维数等于空积 $1$，对应唯一的一维简单模。

**例题 49.6（四条正根一起决定辛表示的维数）。** 在 $C_2$ 中沿用例题 48.6 的坐标，$\rho=2\epsilon_1+\epsilon_2$。取 $\lambda=\omega_1+\omega_2=2\epsilon_1+\epsilon_2$，则 $\lambda+\rho=4\epsilon_1+2\epsilon_2$。按正根 $\epsilon_1-\epsilon_2,2\epsilon_2,\epsilon_1+\epsilon_2,2\epsilon_1$ 的次序，维数公式给出的四个比都是 $2$。内积的共同因子 $1/12$ 在每个比中约去，所以维数为 $2^4=16$。若只乘两条简单根的比，所得 $4$ 是这两条链分别给出的长度之积，未计入其他正根对维数的贡献。

## 习题

[查看本章题解](SOLUTIONS.md#第四十九章)

<div data-mb-exercise="ch49-ex01">

**练习 49.1（秩一商与不能相除的权）。** 对 $\mathfrak{sl}_2$，令 $\omega$ 为满足 $\omega(h_1)=1$ 的基本权，$x=e^\omega$。最高权 $\lambda=n\omega$，$n\in\mathbb Z_{\ge0}$。将定理 49.3 的商化为有限和，并从中读出各权及维数。取 $\mu=-(n+2)\omega$，验证命题 49.2 两边均为零，说明该处何以不能用除法恢复权重数。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2（用两个标签计算辛表示的维数）。** 对 $\mathfrak{sp}_4(\mathbb C)$，以 $\lambda=a\omega_1+b\omega_2$ 为最高权，$a,b\in\mathbb Z_{\ge0}$。从四条正根逐项化简维数积。求 $L(\omega_1),L(\omega_2),L(2\omega_1),L(2\omega_2)$ 的维数，并把前三个值分别同自然模、原始二次外幂、伴随模的维数核对。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3（从邻近的根权读出零权）。** 在 $C_2$ 伴随模中，各非零根权重数为一，最高权为 $2\omega_1$。只用四条正根的长度、命题 48.4 和 Freudenthal 等式求零权重数，并用根空间分解核对答案。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4（交错和中的一次消去）。** 在 $C_2$ 中用推论 49.4 求 $L(\omega_2)$ 的零权重数。写出哪些 Weyl 群元素给出非零的 $p$ 项，并逐项列出相应正根分拆。可用长根反射翻转各坐标、短根 $\epsilon_1-\epsilon_2$ 的反射交换坐标。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5（张量积中的两个墙上项）。** 设 $M$ 是有限维 $\mathfrak g$-模，其权重数记为 $m_M(\nu)$。由 $\operatorname{ch}M$ 的 Weyl 不变性证明
$$
D\,\operatorname{ch}(L(\lambda)\otimes M)
 =\sum_{\nu}m_M(\nu)A_{\lambda+\rho+\nu}.
$$
在 $C_2$ 中取 $\lambda=\omega_2$、$M=L(\omega_1)$。列出四个平移后的权，判断哪些在反射墙上，并给出张量积的全部不可约因子及重数。

</div>
