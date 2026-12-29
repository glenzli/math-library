# #h-fd7fb08381a7aa93 参数区间与商映射

引理 #h-5233dd96875e5208（乘上参数区间的商映射）：若 $q:Z\to Q$ 是商映射，则 $q\times\operatorname{id}_I:Z\times I\to Q\times I$ 也是商映射。

证明：记 $p=q\times\operatorname{id}_I$。它连续且满射。取 $W\subseteq Q\times I$ 使 $p^{-1}(W)$ 开，取 $(y,t)\in W$。选 $z\in q^{-1}(y)$。由 $p^{-1}(W)$ 开，可取紧子区间 $K\subseteq I$，使 $t$ 在 $K$ 的相对内部且 $\{z\}\times K\subseteq p^{-1}(W)$。若 $t$ 是 $I$ 的端点，可取以该点为端点且长度为正的 $K$。

令 $E=\{z'\in Z:\{z'\}\times K\subseteq p^{-1}(W)\}$。对每个 $z'\in E$，以及每个 $s\in K$，取 $z'$ 的开邻域 $N_s$ 和 $s$ 在 $I$ 中的开邻域 $V_s$，使 $N_s\times V_s\subseteq p^{-1}(W)$。用 $K$ 的紧致性选出有限多个 $V_s$ 覆盖 $K$。相应的 $N_s$ 的交是 $z'$ 的开邻域，包含于 $E$。故 $E$ 开。由于条件只取决于 $q(z')$，有 $q^{-1}(q(E))=E$，从而 $q(E)$ 在 $Q$ 中开。集合 $q(E)\times\operatorname{int}_I K$ 是 $(y,t)$ 的一个开邻域，包含于 $W$。这对每个 $(y,t)\in W$ 都成立，故 $W$ 开。
