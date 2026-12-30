# #h-c025ad97bc564e84 覆盖变换与正规化子

命题 #h-84ce9c1831121ed9（覆盖变换由一点确定）：覆盖 $p:E\to X$ 的**覆盖变换**是满足 $p\circ T=p$ 的同胚 $T:E\to E$。若 $E$ 道路连通，则一个覆盖变换由它在一个点的取值唯一确定。理由是，对任意从该点出发的路径，$T$ 作用后的路径是同一条投影从新起点出的提升，终点由命题 3.2 唯一确定。

命题 #h-923ba18bffb0293e（覆盖变换的正规化子商）：在定理 3.4 的假设下，$X_H$ 的覆盖变换群同构于 $N(H)/H$，其中 $N(H)=\{g\in\pi_1(X,x_0):gHg^{-1}=H\}$。

证明：对以 $x_0$ 为基点的路径代表 $\gamma$，若 $[\gamma]\in N(H)$，令

$$
T_\gamma([\alpha]_H)=[\gamma*\alpha]_H.
$$

若 $\alpha\sim_H\beta$，则 $[\gamma*\alpha*\bar\beta*\bar\gamma]\in H$，故公式不依赖于 $\alpha$ 的代表。改变 $\gamma$ 为同伦的代表也不改变公式。该变换把基开集 $B([\alpha]_H,U)$ 送到 $B([\gamma*\alpha]_H,U)$，并且在终点坐标中为恒等，因此连续。$T_{\bar\gamma}$ 为其逆，故是覆盖变换。复合 $T_\gamma\circ T_\delta$ 的公式为 $T_{\gamma*\delta}$。映射到覆盖变换群的核由 $T_\gamma(e_0)=e_0$ 刻画，恰为 $H$。

反过来，设覆盖变换 $T$ 将 $e_0$ 送到 $[\gamma]_H$。环路 $\alpha$ 从 $[\gamma]_H$ 提升后回到该点，当且仅当 $[\gamma*\alpha*\bar\gamma]\in H$，所以在新点上得到的子群为 $[\gamma]^{-1}H[\gamma]$。但覆盖变换与投影交换，把闭提升双射到闭提升，故这个新子群仍是 $H$。于是 $[\gamma]\in N(H)$，并且 $T$ 与 $T_\gamma$ 在 $e_0$ 上相等，由唯一性二者相等。得到所求同构。
